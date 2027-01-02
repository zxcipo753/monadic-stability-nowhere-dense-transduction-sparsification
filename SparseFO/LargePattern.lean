module
public import SparseFO.TailRealization
public import SparseFO.MarkedRecords
public import Mathlib.SetTheory.Cardinal.Order

@[expose] public section
open Function Set
open scoped Classical
namespace SparseFO

theorem large_pattern (C : Type) :
    ∃ (H G : Type) (_ : LinearOrder H) (_ : LinearOrder G)
      (r : LeftAxis H → G → Prop) (a : Set C → H) (b : Set C → G),
      RichIndices r ∧ (∀ i j, ¬ r (Initial i) j) ∧
        ∀ i j, r (TailIndex (a i)) (b j) ↔ i = j := by
  let _ : LinearOrder (ℕ × Set C) := LinearOrder.lift' _ embeddingToCardinal.injective
  let H := ℕ ×ₗ (ℕ × Set C)
  let _ : LinearOrder (Set H) := LinearOrder.lift' _ embeddingToCardinal.injective
  let G := ℕ ×ₗ Set H
  let r := fun (x : LeftAxis H) (y : G) =>
    Sum.elim (fun _ => False) (fun z => z ∈ (ofLex y).2) (ofLex x)
  let a := fun i : Set C => (toLex (0,0,i) : H)
  refine ⟨H,G,inferInstance,inferInstance,r,a,fun j => toLex (0,{a j}),?_,
    fun _ _ h => h,fun i j => ?_⟩
  · intro m k d P
    let e := Fintype.equivFin (Fin d → Prop)
    let f := fun i (u : Fin m) => (toLex (u.val,(e i).val,∅) : H)
    let g := fun (j : Fin d) (v : Fin k) => (toLex (v.val,
      {z | ∃ i u, f i u = z ∧ i j ∧ P u v}) : G)
    refine ⟨f,g,fun i _ _ h => Prod.Lex.left _ _ h,fun j _ _ h => Prod.Lex.left _ _ h,
      fun i j u v => ?_⟩
    change (∃ i' u', f i' u' = f i u ∧ i' j ∧ P u' v) ↔ _
    constructor
    · rintro ⟨i',u',eq,h,t⟩
      have hi : i' = i := e.injective (Fin.ext (congrArg (fun z : H => (ofLex z).2.1) eq))
      have hu : u' = u := Fin.ext (congrArg (fun z : H => (ofLex z).1) eq)
      exact ⟨hi ▸ h,hu ▸ t⟩
    exact fun ⟨p,t⟩ => ⟨_,_,rfl,p,t⟩
  change a i = a j ↔ _
  exact ⟨fun h => congrArg (fun z : H => (ofLex z).2.2) h,congrArg a⟩

variable {L T V : ℕ → Type} {X Y A H G C : Type} [LinearOrder H] [LinearOrder G]
    {D : StructureOn L Y} {E : StructureOn T X} {q : (A → Y) → X} {f : X → Y}
    {s : SortCodes L T A} {M : Set X} {r : LeftAxis H → G → Prop}

theorem matching_clash [∀ n, Countable (T n)] [Nonempty X] [Finite A]
    (p : Presents s D E q f) (low : TupleOmission D) (cover : ∀ x, ∃ a, ByRule E q a x)
    (el : ElementaryBase E M) (rich : RichIndices r) (zero : ∀ i j, ¬ r (Initial i) j)
    (a : Set C → H) (b : Set C → G) (matchbit : ∀ i j, r (TailIndex (a i)) (b j) ↔ i = j)
    (x : LeftAxis H → X) (y : G → X) (early : ∀ i, x (Initial i) ∈ M)
    (inv : TailInvariant E M r x y) {F : StructureOn V X} (ext : UnaryExtension E F)
    {φ : Bare V TwoRoles} (code : RecordSpace T φ C)
    (hit : ∀ i j, AtPair F φ (x i) (y j) ↔ r i j) : False := by
  obtain ⟨B,inc,sub,small,e⟩ := inner_hull E (range (x ∘ Initial))
    (countable_range _) el (by rintro _ ⟨i,rfl⟩; exact early i)
  have fs := tail_fs rich zero inv (omit_interpreted p.down low) sub
    (fun i => inc ⟨i,rfl⟩)
  obtain ⟨U,W,hu,hw,h,c,g⟩ := rule_partition e fs (real_split p low e) cover
  have v : x (Initial 0) ∈ U ∩ W := by rw [g]; exact inc ⟨0,rfl⟩
  exact marked_matching T φ code small h c ⟨_,v.2,v.1⟩ ext
    (y ∘ b) (x ∘ TailIndex ∘ a) (fun i => hw ⟨b i,rfl⟩) (fun i => hu ⟨a i,rfl⟩)
    fun i j => (hit _ _).trans (matchbit i j)

end SparseFO
