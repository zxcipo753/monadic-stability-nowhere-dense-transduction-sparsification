module
public import SparseFO.ClosedSides

@[expose] public section
open Function Set
open scoped Classical
namespace SparseFO
variable {L : ℕ → Type} {X I : Type} {D : StructureOn L X} {M A B : Set X} {x y z : X}

theorem opposite_rectangle (el : ElementaryBase D M) (h : MaxSides D M B A)
    (hy : y ∈ B) (hz : z ∈ A) (oy : y ∉ A) (oz : z ∉ B)
    {R : X → X → Prop} (test : ReadsTwo (RealChart D M) (RealChart D M) R)
    (yes : R y z) (s : ℕ) : RectangleOf R s := by
  have out (a : X) (g : a ∈ Resident (RealChart D M)) : a ∈ B ∩ A := by
    rw [common_base el h]
    obtain ⟨v,hv,rfl⟩ := g
    exact hv ()
  have t := h.fs _ _ (Point y) (Point z) (fun _ => hy) (fun _ => hz)
  let C := RealChart D M
  have i := image_independent (C := C) (E := C) (f := C.read) (g := C.read) el
    C.kernel C.kernel ((fs_product el).mp t)
  exact image_rectangle i (fun e => oy (out y e).2) (fun e => oz (out z e).1) test yes s

theorem pair_side (el : ElementaryBase D M) (h : MaxSides D M B A)
    (hy : y ∈ B ∪ A) (hz : z ∈ B ∪ A)
    {d : Bare L TwoRoles} {s : ℕ} (hit : AtPair D d y z) (ban : ¬ RectangleOf (AtPair D d) s) :
    InBase B (AtTwo y z) ∨ InBase A (AtTwo y z) := by
  have test : ReadsTwo (RealChart D M) (RealChart D M) (AtPair D d) := by
    apply over_congr (bare_over D d M)
    intro v
    apply iff_of_eq
    unfold AtPair Interp
    rw [show (Empty.elim : Empty → Finset X) = fun _ => ∅ from funext fun i => i.elim]
    apply congrArg (RealSat D d (fun _ => ∅))
    funext i; cases i <;> rfl
  have both {T : Set X} (p : y ∈ T) (q : z ∈ T) : InBase T (AtTwo y z) := by
    rintro (_|_); exact p; exact q
  by_contra no
  rcases hy with p|p
  · have q : z ∉ B := fun e => no (.inl (both p e))
    have r := hz.resolve_left q
    exact ban (opposite_rectangle el h p r (fun e => no (.inr (both e r))) q test hit s)
  have q : z ∉ A := fun e => no (.inr (both p e))
  have r := hz.resolve_right q
  obtain ⟨a,b,ia,ib,t⟩ := opposite_rectangle el h r p q (fun e => no (.inl (both e r)))
    (R := flip (AtPair D d)) (binary_flip test) hit s
  exact ban ⟨b,a,ib,ia,fun i j => t j i⟩

theorem rules_split (el : ElementaryBase D M) (h : MaxSides D M B A)
    {W : Type} {q : (I → W) → X} (real : ∀ w, Splittable D M (q fun _ => w))
    {a : SortRule L} (present : ByRule D q a x) : x ∈ B ∪ A := by
  induction a generalizing x with
  | real =>
    obtain ⟨w,rfl⟩ := present
    exact maximal_split h (real w)
  | pair a b s d g ia ib =>
    obtain ⟨ban,y,z,ey,ez,hit,one⟩ := present
    have test : BinaryOver D M (fun v (u : Unit → X) => RuleGraph D g v (u ())) := by
      apply over_congr (bare_over D g M)
      intro v
      apply iff_of_eq
      apply congrArg (Interp D g)
      funext i; cases i <;> rfl
    have step := closed_sides el h (R := RuleGraph D g) test one
    exact (pair_side el h (ia ey) (ib ez) hit ban).imp step.1 step.2
  | many a k t g ih =>
    obtain ⟨_,big,recov,v,hv,hit⟩ := present
    by_contra no
    have bad (s : Finset (Fin k)) (sz : s.card = t) :
        (∃ i ∈ s, v i ∉ B) ∧ (∃ i ∈ s, v i ∉ A) := by
      let R := fun (u : ↥s → X) z => ∃ w, RuleGraph D g w z ∧ ∀ i : ↥s, w i.val = u i
      have one (z) : R (fun i => v i.val) z ↔ x = z := by
        constructor
        · rintro ⟨w,e,f⟩
          exact recov s sz _ _ _ _ hit e fun i hi => (f ⟨i,hi⟩).symm
        rintro rfl
        exact ⟨v,hit,fun _ => rfl⟩
      have test : BinaryOver D M (fun u (b : Unit → X) => R u (b ())) := by
        let l : Fin k ⊕ Unit → Fin k ⊕ (↥s ⊕ Unit) := Sum.map id Sum.inr
        apply over_congr (over_ex (over_and (over_pre (bare_over D g M) l)
          (over_all fun i : ↥s => over_equal D M (.inl i.val) (.inr (.inl i)))))
        intro u
        apply exists_congr
        intro w
        apply and_congr_left
        intro _
        apply iff_of_eq
        apply congrArg (Interp D g)
        funext i; cases i <;> rfl
      have step := closed_sides el h (R := R) test one
      constructor
      · by_contra! all
        exact no (.inl (step.1 (fun i => all _ i.property)))
      by_contra! all
      exact no (.inr (step.2 (fun i => all _ i.property)))
    obtain ⟨i,nb,na⟩ := unavoidable_overlap big (fun i => v i ∉ B) (fun i => v i ∉ A)
      (fun s e => (bad s e).1) (fun s e => (bad s e).2)
    exact na ((ih (hv i)).resolve_left nb)

end SparseFO
