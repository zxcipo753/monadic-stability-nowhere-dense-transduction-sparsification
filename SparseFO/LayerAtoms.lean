module
public import SparseFO.LayerCodes

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L T : ℕ → Type} {W Y : Ω → Type} {I J : Type}
    {D : ∀ o, StructureOn L (W o)} {E : ∀ o, StructureOn T (Y o)}
    (F : Layer D E I)

def OldTest (R : ∀ o, (J → W o) → Prop) (o : Ω) (v : J → Y o) :=
  ∃ a, F.inc o ∘ a = v ∧ R o a

def OnOld (o : Ω) (y : Y o) := ∃ w, F.inc o w = y

theorem old_points (o : Ω) (v : J → Y o) : (∀ j, OnOld F o (v j)) ↔ ∃ a, F.inc o ∘ a = v := by
  constructor
  · intro t
    unfold OnOld at t
    choose a h using t
    exact ⟨_,funext h⟩
  rintro ⟨a,rfl⟩ j
  exact ⟨_,rfl⟩

theorem layer_old_atom [Finite J] {R : ∀ o, (J → W o) → Prop} (t : FamilyTest D R) :
    FamilyTest D (fun o v => OldTest F R o (Decoded (LayerValue F o) v)) := by
  apply ft_congr (ft_and (layer_domain F Prod.mk) (ft_pre t (fun j => (j,Sum.inl false))))
  intro o v
  constructor
  · rintro ⟨h,e⟩
    exact ⟨_,funext fun j => ((layer_old F o _ _).mpr ⟨h j,rfl⟩).symm,e⟩
  rintro ⟨a,e,t⟩
  have z (j) := (layer_old F o (v ∘ Prod.mk j) (a j)).mp (congrFun e.symm j)
  exact ⟨fun j => (z j).1,(show v ∘ (fun j => (j,Sum.inl false)) = a from
    funext fun j => (z j).2).symm ▸ t⟩

theorem layer_new_atom [Finite I] (f : I → J) (z : J) :
    FamilyTest D (fun o (v : J × LayerSlot I → _) =>
      LayerGraph F o (Decoded (LayerValue F o) v ∘ f) (LayerValue F o (v ∘ Prod.mk z))) := by
  let a := fun j => ((f j,Sum.inl false) : J × LayerSlot I)
  let b := fun i => ((z,Sum.inr i) : J × LayerSlot I)
  let e := fun i => Prod.mk (f i) (β := LayerSlot I)
  have t := ft_all (F := fun i o v => ¬ UseLayer F o (v ∘ e i))
    fun i => ft_not (ft_pre (layer_live F) (e i))
  apply ft_congr (ft_and t (ft_and (ft_pre (layer_live F) (Prod.mk z))
    (ft_pre F.ker (Sum.elim a b))))
  intro o v
  let w := v ∘ Prod.mk z
  constructor
  · rintro ⟨h,k,d,_,u⟩
    refine ⟨v ∘ a,d,funext fun i => ((layer_old F o _ _).mpr ⟨h i,rfl⟩).symm,?_⟩
    rw [LayerValue,ite_eq_left k]
    exact u
  rintro ⟨c,h,d,u⟩
  have g (i) := (layer_old F o (v ∘ e i) (c i)).mp (congrFun d.symm i)
  have eq : v ∘ a = c := funext fun i => (g i).2
  have k : UseLayer F o w := by
    by_contra bad
    exact F.disj o c h _ (u.trans (ite_eq_right bad))
  refine ⟨fun i => (g i).1,k,?_⟩
  change F.live o (v ∘ a) ∧ F.live o (w ∘ Sum.inr) ∧ F.put o (v ∘ a) = F.put o (w ∘ Sum.inr)
  rw [eq]
  exact ⟨h,k.2,u.trans (ite_eq_left k)⟩

structure LayerLanguage : Prop where
  old : ∀ n r, FamilyTest E (OldTest F (fun o => D o n r))
  graph : FamilyTest E (fun o (v : I ⊕ Unit → _) => LayerGraph F o (v ∘ Sum.inl) (v (.inr ())))
  atoms : ∀ n r, FamilyTest D (fun o v => E o n r (Decoded (LayerValue F o) v))

theorem layer_codes [∀ o, Nontrivial (W o)] (h : LayerLanguage F) :
    FamilyCodes D E (LayerValue F) := ⟨layer_onto F,layer_equal F,h.atoms⟩

theorem layer_old_test [Finite I] (h : LayerLanguage F) :
    FamilyTest E (fun o v => OnOld F o (v ())) := by
  apply ft_congr (ft_not (ft_ex h.graph))
  intro o v
  constructor
  · intro b
    rcases F.cover o (v ()) with g|⟨a,d,e⟩
    · exact g
    exact (b ⟨F.inc o ∘ a,a,d,rfl,e⟩).elim
  rintro ⟨w,hw⟩ ⟨_,a,d,_,e⟩
  exact F.disj o a d w (e.trans hw.symm)

theorem layer_preimage [Finite I] [∀ o, Nontrivial (W o)] (h : LayerLanguage F)
    (p : Bare T J) : FamilyTest D (fun o v => Interp (E o) p (F.inc o ∘ v)) := by
  apply ft_congr (ft_pre (family_pull (layer_codes F h) p) Prod.fst)
  intro o v
  have e : Decoded (LayerValue F o) (v ∘ (Prod.fst : J × LayerSlot I → J)) = F.inc o ∘ v :=
    funext fun j => layer_diagonal F o (v j)
  rw [e,show (fun _ => ∅ : Empty → Finset (Y o)) = Empty.elim by funext i; exact i.elim]
  rfl

end
end SparseFO
