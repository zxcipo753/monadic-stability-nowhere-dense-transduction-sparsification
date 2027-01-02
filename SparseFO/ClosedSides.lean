module
public import SparseFO.MaximalSides

@[expose] public section
open Function Set
open scoped Classical
namespace SparseFO
variable {L : ℕ → Type} {X I J : Type} {D : StructureOn L X} {M A B : Set X} {x : X}

def ExtendBy (J : Type) (f : (I → X) → X) (u : I ⊕ J → X) :=
  WithOne (u ∘ Sum.inr) (f (u ∘ Sum.inl))

theorem extend_spells [Finite J] {f : (I → X) → X} (hf : Spells (RealChart D M) f) :
    Spells (FlatChart D M (Unit ⊕ J)) (ExtendBy J f) := by
  let g : I ⊕ Unit → (I ⊕ J) ⊕ (Unit ⊕ J) := Sum.map Sum.inl Sum.inl
  apply over_congr (over_and (over_pre hf g)
    (over_all fun j : J => over_equal D M (.inl (.inr j)) (.inr (.inr j))))
  intro a
  constructor
  · rintro ⟨h,s⟩
    funext i
    rcases i with (_|j)
    · exact h
    exact s j
  intro e
  exact ⟨congrFun e (.inl ()),fun j => congrFun e (.inr j)⟩

theorem closed_sides [Finite I] (el : ElementaryBase D M) (h : MaxSides D M B A)
    {v : I → X}
    {R : (I → X) → X → Prop} (test : BinaryOver D M fun u (w : Unit → X) => R u (w ()))
    (at_v : ∀ y, R v y ↔ x = y) :
    (InBase B v → x ∈ B) ∧ (InBase A v → x ∈ A) := by
  obtain ⟨f,hf,rfl⟩ := isolate_name (C := RealChart D M) (R := R) el test at_v
  constructor
  · intro hv
    apply h.outer
    apply extend_outer
    intro J V _ _ b a hb ha
    have e : InBase B (Sum.elim v b) := by rintro (i|i); exact hv i; exact hb i
    exact fs_images (f := ExtendBy J f) (g := id) el (h.fs _ _ _ _ e ha)
      (extend_spells hf) (FlatChart D M V).kernel
  intro hv
  apply h.inner
  apply extend_inner
  intro J V _ _ b a hb ha
  have e : InBase A (Sum.elim v a) := by rintro (i|i); exact hv i; exact ha i
  exact fs_images (f := id) (g := ExtendBy V f) el (h.fs _ _ _ _ hb e)
    (FlatChart D M J).kernel (extend_spells hf)

theorem common_base (el : ElementaryBase D M) (h : MaxSides D M B A) : B ∩ A = M := by
  ext z
  constructor
  · rintro ⟨hb,ha⟩
    have t := h.fs _ _ (Point z) (Point z) (fun _ => hb) (fun _ => ha)
    obtain ⟨c,mc,e⟩ := t (fun u v => u () = v ()) (RealChart D M).kernel rfl
    exact (show c () = z from e) ▸ mc ()
  intro hz
  have t : BinaryOver D M (fun (_ : Empty → X) (b : Unit → X) => z = b ()) :=
    over_fix (RealChart D M).kernel (Sum.map id Sum.inr) (a := Point z) (fun _ => hz)
  have res := closed_sides el h (v := Empty.elim) (R := fun _ y => z = y) t (fun _ => Iff.rfl)
  exact ⟨res.1 (fun i => i.elim),res.2 (fun i => i.elim)⟩

end SparseFO
