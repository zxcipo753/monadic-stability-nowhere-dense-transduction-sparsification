module
public import SparseFO.LayerAtoms

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L T : ℕ → Type} {W Y : Ω → Type} {I J : Type}
    {D : ∀ o, StructureOn L (W o)} {E : ∀ o, StructureOn T (Y o)}
    (F : Layer D E I)

variable [Finite I] (h : LayerLanguage F)
    (c : ∀ o, W o) (anchor : FamilyTest E (fun o v => v () = F.inc o (c o)))

def LayerRet (o : Ω) (y : Y o) := if t : OnOld F o y then t.choose else c o

omit [Finite I] in
theorem layer_ret_inc (o : Ω) (w : W o) : LayerRet F c o (F.inc o w) = w := by
  have t : OnOld F o (F.inc o w) := ⟨w,rfl⟩
  rw [LayerRet,dite_eq_left t]
  exact F.inj o t.choose_spec

include h anchor
theorem layer_ret_test :
    FamilyTest E (fun o v => v false = F.inc o (LayerRet F c o (v true))) := by
  have a := ft_pre (layer_old_test F h) (fun _ => true)
  apply ft_congr (ft_or (ft_and a (ft_eq E false true))
    (ft_and (ft_not a) (ft_pre anchor (fun _ => false))))
  intro o v
  by_cases e : OnOld F o (v true)
  · simp only [comp_apply,e,true_and,not_true_eq_false,false_and,or_false]
    rw [LayerRet,dite_eq_left e,e.choose_spec]
  simp [LayerRet,e]

theorem layer_sub_ret [Finite J] {K : Type} (f : J → K)
    {R : ∀ o, (J ⊕ K → Y o) → Prop} (a : FamilyTest E R) :
    FamilyTest E (fun o v => R o (Sum.elim (F.inc o ∘ LayerRet F c o ∘ v ∘ f) v)) := by
  let m (j : J) (b : Bool) : J ⊕ K := if b then .inr (f j) else .inl j
  have t := ft_all (F := fun j o v => (v ∘ m j) false = F.inc o (LayerRet F c o ((v ∘ m j) true)))
    fun j => ft_pre (layer_ret_test F h c anchor) (m j)
  apply ft_congr (ft_ex (ft_and t a))
  intro o v
  exact ⟨fun ⟨u,g,e⟩ => (show u = F.inc o ∘ LayerRet F c o ∘ v ∘ f from funext g) ▸ e,
    fun e => ⟨_,fun _ => rfl,e⟩⟩

theorem layer_up : FamilyCodes E D (fun o (v : Unit → Y o) => LayerRet F c o (v ())) := by
  constructor
  · exact fun o w => ⟨Point (F.inc o w),layer_ret_inc F c o w⟩
  · let f : Bool → TwoRoles := fun b => if b then .inr () else .inl ()
    apply ft_congr (layer_sub_ret F h c anchor f (ft_eq E (Sum.inl false) (Sum.inl true)))
    intro o v
    exact (F.inj o).eq_iff
  intro n r
  apply ft_congr (layer_sub_ret F h c anchor (fun j : Fin n => (j,()))
    (ft_pre (h.old n r) Sum.inl))
  intro o v
  constructor
  · rintro ⟨a,e,g⟩
    have same : a = Decoded (fun t : Unit → Y o => LayerRet F c o (t ())) v :=
      funext fun j => F.inj o (congrFun e j)
    rwa [← same]
  exact fun t => ⟨_,rfl,t⟩

omit anchor in
theorem layer_q_test :
    FamilyTest E (fun o (v : LayerSlot I ⊕ Unit → _) =>
      ∃ a, F.inc o ∘ a = v ∘ Sum.inl ∧ v (.inr ()) = LayerValue F o a) := by
  let z := (Sum.inr () : LayerSlot I ⊕ Unit)
  let f : I ⊕ Unit → LayerSlot I ⊕ Unit := Sum.map Sum.inr id
  let i : Bool → LayerSlot I ⊕ Unit := fun b => .inl (.inl b)
  have old := ft_all (F := fun j o (v : LayerSlot I ⊕ Unit → _) => OnOld F o (v (.inl j)))
    fun j => ft_pre (layer_old_test F h) (fun _ => Sum.inl (β := Unit) j)
  have live := ft_ex (ft_pre h.graph (Sum.elim (fun j => .inr (f (.inl j)))
    (fun _ => .inl ())))
  have ne := ft_not (ft_eq E (i false) (i true))
  apply ft_congr (ft_and old (ft_or (ft_and ne (ft_pre h.graph f))
    (ft_and (ft_not (ft_and ne live)) (ft_eq E z (i false)))))
  intro o v
  by_cases e : ∃ a, F.inc o ∘ a = v ∘ Sum.inl
  · obtain ⟨a,ea⟩ := e
    have unique {J : Type} {x y : J → W o} (d : F.inc o ∘ x = F.inc o ∘ y) : x = y :=
      funext fun j => F.inj o (congrFun d j)
    have gr (y) : LayerGraph F o (fun j => v (f (.inl j))) y ↔
        F.live o (a ∘ Sum.inr) ∧ F.put o (a ∘ Sum.inr) = y := by
      have g : F.inc o ∘ (a ∘ Sum.inr) = fun j => v (f (.inl j)) :=
        funext fun j => congrFun ea (.inr j)
      rw [← g]
      exact ⟨fun ⟨b,l,s,t⟩ => unique s ▸ And.intro l t,fun t => ⟨_,t.1,rfl,t.2⟩⟩
    have nv : (v (i false) ≠ v (i true)) ↔ a (.inl false) ≠ a (.inl true) :=
      not_congr (by rw [show v (i false) = _ from (congrFun ea (.inl false)).symm,
        show v (i true) = _ from (congrFun ea (.inl true)).symm]; exact (F.inj o).eq_iff)
    have t : (∃ y : Unit → Y o, LayerGraph F o (fun j => v (f (.inl j))) (y ())) ↔
        F.live o (a ∘ Sum.inr) := ⟨fun ⟨_,s⟩ => ((gr _).mp s).1,
          fun s => ⟨Point _,(gr _).mpr ⟨s,rfl⟩⟩⟩
    have rhs : (∃ b, F.inc o ∘ b = v ∘ Sum.inl ∧ v (.inr ()) = LayerValue F o b) ↔
        v z = LayerValue F o a := ⟨fun ⟨_,s,b⟩ => unique (s.trans ea.symm) ▸ b,fun b => ⟨a,ea,b⟩⟩
    rw [rhs,and_iff_right (show ∀ j, OnOld F o (v (.inl j)) from fun j => ⟨_,congrFun ea j⟩)]
    change ((v (i false) ≠ v (i true)) ∧ LayerGraph F o (fun j => v (f (.inl j))) (v z)) ∨
      (¬ (v (i false) ≠ v (i true) ∧ ∃ y : Unit → Y o,
        LayerGraph F o (fun j => v (f (.inl j))) (y ()))) ∧ v z = v (i false) ↔ _
    rw [nv,t,gr,show v (i false) = _ from (congrFun ea (.inl false)).symm,LayerValue]
    unfold UseLayer
    split <;> grind
  exact iff_of_false (fun t => e ((old_points F o (v ∘ Sum.inl)).mp t.1))
    (fun ⟨a,s,_⟩ => e ⟨_,s⟩)

theorem layer_presentation [∀ o, Nontrivial (W o)] :
    ∃ p : SortCodes L T (LayerSlot I), ∀ o, Presents p (D o) (E o) (LayerValue F o) (LayerRet F c o) := by
  obtain ⟨a,ha⟩ := family_codes (layer_codes F h)
  obtain ⟨b,hb⟩ := family_codes (layer_up F h c anchor)
  let f := (Sum.inr : LayerSlot I → Unit ⊕ LayerSlot I)
  obtain ⟨g,hg⟩ := layer_sub_ret F h c anchor f
    (ft_pre (layer_q_test F h) (Sum.map id Sum.inl))
  refine ⟨⟨a,b,g⟩,fun o => ⟨ha o,hb o,fun x v => (hg o _).trans ?_⟩⟩
  constructor
  · rintro ⟨u,e,t⟩
    have eq : u = LayerRet F c o ∘ v := funext fun j => F.inj o (congrFun e j)
    exact eq ▸ t
  exact fun t => ⟨_,rfl,t⟩

end
end SparseFO
