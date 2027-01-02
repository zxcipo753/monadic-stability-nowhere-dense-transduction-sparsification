module
public import SparseFO.FamilyTests

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L T : ℕ → Type} {W Y : Ω → Type} {I J : Type}
    {D : ∀ o, StructureOn L (W o)} {E : ∀ o, StructureOn T (Y o)}

/-- One new sort. The old carrier is embedded by inc. Outside the new
sort all original relations retain their interpretations. -/
structure Layer (D : ∀ o, StructureOn L (W o)) (E : ∀ o, StructureOn T (Y o)) (I : Type) where
  inc : ∀ o, W o → Y o
  inj : ∀ o, Injective (inc o)
  live : ∀ o, (I → W o) → Prop
  put : ∀ o, (I → W o) → Y o
  cover : ∀ o y, (∃ w, inc o w = y) ∨ ∃ a, live o a ∧ put o a = y
  disj : ∀ o a, live o a → ∀ w, put o a ≠ inc o w
  dom : FamilyTest D live
  ker : FamilyTest D (fun o (v : I ⊕ I → _) => live o (v ∘ Sum.inl) ∧ live o (v ∘ Sum.inr) ∧
    put o (v ∘ Sum.inl) = put o (v ∘ Sum.inr))

abbrev LayerSlot (I : Type) := Bool ⊕ I
variable (F : Layer D E I)

def UseLayer (o : Ω) (v : LayerSlot I → W o) :=
  v (.inl false) ≠ v (.inl true) ∧ F.live o (v ∘ Sum.inr)

def LayerValue (o : Ω) (v : LayerSlot I → W o) :=
  if UseLayer F o v then F.put o (v ∘ Sum.inr) else F.inc o (v (.inl false))

def LayerGraph (o : Ω) (a : I → Y o) (y : Y o) :=
  ∃ b, F.live o b ∧ F.inc o ∘ b = a ∧ F.put o b = y

theorem layer_diagonal (o : Ω) (w : W o) : LayerValue F o (fun _ => w) = F.inc o w := by
  simp [LayerValue,UseLayer]

theorem layer_onto [∀ o, Nontrivial (W o)] (o : Ω) : Surjective (LayerValue F o) := by
  intro y
  rcases F.cover o y with ⟨w,rfl⟩|⟨a,h,rfl⟩
  · exact ⟨_,layer_diagonal F o w⟩
  obtain ⟨x,z,ne⟩ := exists_pair_ne (W o)
  let v := Sum.elim (fun i : Bool => if i then z else x) a
  have t : UseLayer F o v := ⟨ne,h⟩
  exact ⟨v,ite_eq_left t⟩

theorem layer_live : FamilyTest D (UseLayer F) :=
  ft_and (ft_not (ft_eq (I := LayerSlot I) D (.inl false) (.inl true))) (ft_pre F.dom Sum.inr)

theorem layer_old (o : Ω) (v : LayerSlot I → W o) (x : W o) :
    LayerValue F o v = F.inc o x ↔ ¬ UseLayer F o v ∧ v (.inl false) = x := by
  by_cases e : UseLayer F o v
  · exact iff_of_false (by rw [LayerValue,ite_eq_left e]; exact F.disj _ _ e.2 _) (fun h => h.1 e)
  rw [LayerValue,ite_eq_right e,(F.inj o).eq_iff]
  simp [e]

theorem layer_equal :
    FamilyTest D (fun o (v : LayerSlot I ⊕ LayerSlot I → _) =>
      LayerValue F o (v ∘ Sum.inl) = LayerValue F o (v ∘ Sum.inr)) := by
  have u := ft_pre (layer_live F) (Sum.inl (β := LayerSlot I))
  have w := ft_pre (layer_live F) (Sum.inr (α := LayerSlot I))
  apply ft_congr (ft_or
    (ft_and (ft_and u w) (ft_pre F.ker (Sum.map Sum.inr Sum.inr)))
    (ft_and (ft_and (ft_not u) (ft_not w)) (ft_eq D (.inl (.inl false)) (.inr (.inl false)))))
  intro o v
  let a := v ∘ (Sum.inl : LayerSlot I → _)
  let b := v ∘ (Sum.inr : LayerSlot I → _)
  change ((UseLayer F o a ∧ UseLayer F o b) ∧ F.live o (a ∘ Sum.inr) ∧ F.live o (b ∘ Sum.inr) ∧
      F.put o (a ∘ Sum.inr) = F.put o (b ∘ Sum.inr)) ∨
    (¬ UseLayer F o a ∧ ¬ UseLayer F o b) ∧ a (.inl false) = b (.inl false) ↔
    LayerValue F o a = LayerValue F o b
  by_cases ha : UseLayer F o a
  · by_cases hb : UseLayer F o b
    · simp [LayerValue,ha,hb,ha.2,hb.2]
    simp [LayerValue,ha,hb,F.disj o _ ha.2]
  by_cases hb : UseLayer F o b
  · simp [LayerValue,ha,hb,Ne.symm (F.disj o _ hb.2 _)]
  simp [LayerValue,ha,hb,(F.inj o).eq_iff]

theorem layer_domain [Finite J] (f : J → LayerSlot I → J × LayerSlot I) :
    FamilyTest D (fun o (v : J × LayerSlot I → _) => ∀ j, ¬ UseLayer F o (v ∘ f j)) := by
  exact ft_all fun j => ft_not (ft_pre (layer_live F) (f j))

end
end SparseFO
