module
public import SparseFO.Boards
public import SparseFO.Sequence

@[expose] public section
open Finset
namespace SparseFO

variable {X Y : Type}

/-- Force symmetry only on the final adjacency output. -/
def SimpleOutput (R : X → X → Prop) (x y : X) := x ≠ y ∧ R x y ∧ R y x

theorem simple_output (R : X → X → Prop) :
    Simple (SimpleOutput R) ∧ (Simple R → SimpleOutput R = R) := by
  refine ⟨⟨fun _ h => h.1 rfl,fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩,?_⟩
  intro h
  funext x y
  exact propext ⟨fun a => a.2.1,fun e =>
    ⟨fun eq => h.1 _ (eq ▸ e : R y y),e,h.2 _ _ e⟩⟩

def RepeatPair (r : ℕ) (a : X × X) (i : Fin (r+r)) : X :=
  if i.val < r then a.1 else a.2

theorem short_list_sharp (r : ℕ) (a b : X × X) (t : Finset (Fin (r+r)))
    (size : r < t.card) (agree : ∀ i ∈ t, RepeatPair r a i = RepeatPair r b i) : a = b := by
  have left : ∃ i ∈ t, i.val < r := by
    by_contra! bad
    have sub : t ⊆ (univ.image (Fin.natAdd r : Fin r → Fin (r+r))) := by
      intro i hi
      have := bad i hi
      exact mem_image.mpr ⟨⟨i.val-r,by omega⟩,mem_univ _,Fin.ext (by simp; omega)⟩
    exact size.not_ge ((card_le_card sub).trans (card_image_le.trans (by simp)))
  have right : ∃ i ∈ t, ¬i.val < r := by
    by_contra! bad
    have sub : t ⊆ (univ.image (Fin.castAdd r : Fin r → Fin (r+r))) := by
      intro i hi
      exact mem_image.mpr ⟨⟨i.val,bad i hi⟩,mem_univ _,Fin.ext rfl⟩
    exact size.not_ge ((card_le_card sub).trans (card_image_le.trans (by simp)))
  obtain ⟨i,hi,h⟩ := left
  obtain ⟨j,hj,k⟩ := right
  exact Prod.ext (by simpa [RepeatPair,h] using agree i hi)
    (by simpa [RepeatPair,k] using agree j hj)

theorem pair_marking (R : X → X → Prop) :
    ∃ m : Set (X × X), ∀ x y, R x y ↔ ∃ p ∈ m, p.1 = x ∧ p.2 = y := by
  refine ⟨{p | R p.1 p.2},fun x y => ⟨fun h => ⟨(x,y),h,rfl,rfl⟩,?_⟩⟩
  rintro ⟨⟨a,b⟩,h,rfl,rfl⟩
  exact h

/-- The pair marginal of a joint product, on all formulas with parameters
from M in a common tagged universe. -/
def PairMarginals (D : CountModel X) (M : Set X) (u v : ℕ → X)
    (P Q : Ultrafilter X) :=
  ∀ i j (p : FormulaCode) (l : List X), (∀ z ∈ l, z ∈ M) →
    (CodeSat D p (u i :: v j :: l) ↔
      Mean P (fun a => Mean Q (fun b => CodeSat D p (a :: b :: l))))

variable {I : Type} {Z : I → Type} [DecidableEq I] {i j : I} {k : ℕ}

theorem full_board (D : CountModel X) (M : Set X) (u v : ℕ → X)
    (P Q : Ultrafilter X) (joint : PairMarginals D M u v P Q)
    (pos : 0 < k) (ne : i ≠ j) (R : Matrix Z) (x : (l : I) → Z l)
    (a : Z i → X) (b : Z j → X) (s : ℕ → Z i) (t : ℕ → Z j)
    (rows : ∀ n, u n = a (s n)) (cols : ∀ n, v n = b (t n))
    (p : FormulaCode) (l : List X) (base : ∀ z ∈ l, z ∈ M)
    (over : ∀ y z, PairEval R x i j y z ↔ CodeSat D p (a y :: b z :: l)) :
    let bit := PairEval R x i j (s 0) (t 0)
    (∀ n m, PairEval R x i j (s n) (t m) = bit) ∧ ∀ f g : Fin k → ℕ,
      Promote R i (s ∘ f) (Function.update x j (t 0)) = bit ∧
      Promote R j (t ∘ g) (Function.update x i (s 0)) = bit ∧
      Promote (Promote R j (t ∘ g)) i (s ∘ f) x = bit ∧
      Promote (Promote R i (s ∘ f)) j (t ∘ g) x = bit := by
  have eq (n m) : PairEval R x i j (s n) (t m) = PairEval R x i j (s 0) (t 0) := by
    apply propext
    rw [over,over,← rows,← rows,← cols,← cols,joint n m p l base,joint 0 0 p l base]
  exact ⟨eq,board_votes pos ne x eq⟩

end SparseFO
