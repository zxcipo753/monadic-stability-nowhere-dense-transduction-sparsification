module
public import SparseFO.Blocks

public section
namespace SparseFO

variable {X Y : Type*} {D : X → Y → Prop}

/-- Reachability in the bipartite graph, starting at a row. -/
inductive Reach (D : X → Y → Prop) (x : X) : X ⊕ Y → Prop where
  | start : Reach D x (.inl x)
  | right {a b} : Reach D x (.inl a) → D a b → Reach D x (.inr b)
  | left {a b} : Reach D x (.inr b) → D a b → Reach D x (.inl a)

def MatchingHoles (D : X → Y → Prop) (x : X) :=
  (∀ a c b, Reach D x (.inl a) → Reach D x (.inl c) → Reach D x (.inr b) →
    ¬ D a b → ¬ D c b → a = c) ∧
  (∀ a b d, Reach D x (.inl a) → Reach D x (.inr b) → Reach D x (.inr d) →
    ¬ D a b → ¬ D a d → b = d)

theorem block_reach {A : X → Prop} {B : Y → Prop} (h : Block D A B)
    (low : ¬ Ladder D 3) (rows : Function.Injective D) (cols : Function.Injective (flip D))
    {x : X} (start : Touch D B x) {v : X ⊕ Y} (path : Reach D x v) :
    Sum.elim (Touch D B) (Touch (flip D) A) v := by
  induction path with
  | start => exact start
  | right _ e ih => exact touch_closed h low rows ih e
  | left _ e ih => exact touch_closed (block_flip h) (fun l => low (ladder_flip l)) cols ih e

theorem block_component (low : ¬ Ladder D 3) (rows : Function.Injective D)
    (cols : Function.Injective (flip D)) {x z : X} {y w : Y}
    (nx : x ≠ z) (ny : y ≠ w) (xy : D x y) (xw : D x w) (zy : D z y) (zw : D z w) :
    MatchingHoles D x := by
  let A := fun u => D u y ∧ D u w
  let B := fun v => ∀ u, A u → D u v
  have by' : B y := fun _ hu => hu.1
  have bw : B w := fun _ hu => hu.2
  have h : Block D A B :=
    ⟨⟨x,z,⟨xy,xw⟩,⟨zy,zw⟩,nx⟩,⟨y,w,by',bw,ny⟩,
      fun u => ⟨fun hu _ hv => hv u hu,fun hu => ⟨hu _ by',hu _ bw⟩⟩,fun _ => Iff.rfl⟩
  have hit := @block_reach _ _ D A B h low rows cols x ⟨y,by',xy⟩
  exact ⟨fun _ _ _ a c b => unique_hole h low rows cols (hit a) (hit c) (hit b),
    fun _ _ _ a b d => unique_hole (block_flip h) (fun l => low (ladder_flip l))
      cols rows (hit b) (hit d) (hit a)⟩

/-- Quotient vertices are the realized row and column functions themselves. -/
abbrev Rows (D : X → Y → Prop) := ↥(Set.range D)
abbrev Cols (D : X → Y → Prop) := ↥(Set.range (flip D))

noncomputable def Rep (D : X → Y → Prop) (u : Rows D) : X := Classical.choose u.property

theorem representative (u : Rows D) : D (Rep D u) = u.val :=
  Classical.choose_spec u.property

def Reduced (D : X → Y → Prop) (u : Rows D) (v : Cols D) :=
  D (Rep D u) (Rep (flip D) v)

theorem reduce_row (u : Rows D) (y : Y) :
    Reduced D u ⟨flip D y,y,rfl⟩ ↔ u.val y := by
  have e := congrFun (representative (D := flip D) ⟨flip D y,y,rfl⟩) (Rep D u)
  exact iff_of_eq (e.trans (congrFun (representative u) y))

theorem reduced_free (D : X → Y → Prop) : Function.Injective (Reduced D) := by
  intro a b e
  apply Subtype.ext
  funext y
  apply propext
  rw [← reduce_row,← reduce_row,e]

theorem reduced_low (h : ¬ Ladder D 3) : ¬ Ladder (Reduced D) 3 := by
  rintro ⟨a,b,e⟩
  exact h ⟨Rep D ∘ a,Rep (flip D) ∘ b,e⟩

/-- R.5. The seed may be any four-cycle of the quotient. -/
theorem twin_reduction (low : ¬ Ladder D 3)
    (x z : Rows D) (y w : Cols D) (nx : x ≠ z) (ny : y ≠ w)
    (xy : Reduced D x y) (xw : Reduced D x w) (zy : Reduced D z y) (zw : Reduced D z w) :
    MatchingHoles (Reduced D) x :=
  block_component (reduced_low low) (reduced_free D) (reduced_free (flip D))
    nx ny xy xw zy zw

end SparseFO
