module
public import SparseFO.TaggedPanel
public import SparseFO.PortNetwork

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} {A : Bare L Unit → Prop} {X I J : Type}
  {D : StructureOn L X} {s : Panel K A} {n : ℕ}

theorem stored_small (s : Panel K A) (b : StoredEdge s) : SmallLink K (StoredFormula s b) := by
  cases b with
  | some b => exact (LabelAt s.2.2 b).property
  | none => exact link_of_function (fun _ _ _ _ _ _ t u => Eq.trans (Eq.symm t) u)

theorem named_inj {Z : Type} {v : Z → NamedPoint s D} {i : Option (IndexTag s)}
    (inj : Injective v) (h : ∀ j, some (v j).val.1 = i) : Injective (ForgetName ∘ v) :=
  fun x y e => inj (Subtype.ext (Prod.ext (Option.some.inj ((h x).trans (h y).symm)) e))

theorem tagged_bounds (s : Panel K A) :
    ∃ m, ∀ X D, K X D → ∀ b, ¬ RectangleOf ((TaggedFacts s D).binary b) m := by
  have one (b : StoredEdge s) :
      ∃ m, ∀ X D, K X D → ¬ RectangleOf ((TaggedFacts s D).binary b) m := by
    obtain ⟨d,ban⟩ := stored_small s b
    let P : Pattern := ⟨d,d,fun _ _ => true⟩
    obtain ⟨Q,h⟩ := plain_tags P (Option (IndexTag s))
    let l := Fin.castLE (le_max_left Q.l Q.r)
    let r := Fin.castLE (le_max_right Q.l Q.r)
    refine ⟨max Q.l Q.r,?_⟩
    rintro X D m ⟨a,c,f,g,u⟩
    obtain ⟨p,i,j,x,y⟩ := h (fun z => some (a (l z)).val.1) (fun z => some (c (r z)).val.1)
    let v := a ∘ l ∘ p.val.1
    let w := c ∘ r ∘ p.val.2
    have vl : Injective l := fun _ _ e => by have t := congrArg Fin.val e; exact Fin.ext t
    have wr : Injective r := fun _ _ e => by have t := congrArg Fin.val e; exact Fin.ext t
    exact ban _ _ m ⟨ForgetName ∘ v,ForgetName ∘ w,
      named_inj (f.comp (vl.comp p.property.1.1.injective)) x,
      named_inj (g.comp (wr.comp p.property.1.2.injective)) y,fun _ _ => u _ _⟩
  choose d h using one
  exact ⟨univ.sup d,fun _ _ m b t =>
    h b _ _ m (rect_down (le_sup (f := d) (mem_univ b)) t)⟩

theorem named_finite (s : Panel K A) (D : StructureOn L X)
    (fin : ∀ p, A p → Finite {x // InsideTag D p x}) : Finite (NamedPoint s D) := by
  let _ : ∀ i, Finite {x // MemberOf s D i x} :=
    fun i => fin _ (LabelAt s.1 i).property
  let f : NamedPoint s D → (Σ i, {x // MemberOf s D i x}) :=
    fun z => ⟨z.val.1,z.val.2,z.property⟩
  exact Finite.of_injective f (fun _ _ e =>
    Subtype.ext (congrArg (fun z : Σ i, {x // MemberOf s D i x} => (z.1,z.2.val)) e))

end
end SparseFO

