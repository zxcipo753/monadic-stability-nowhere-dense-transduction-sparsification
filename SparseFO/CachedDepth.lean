module
public import SparseFO.PathMemory

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n l r Q : ℕ} {E : Fin n → Fin n → Prop} {S C T : Finset (Fin n)}

def savedBall (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) (r : ℕ) :=
  let table := pathTable (rankLists E S) r
  let idx := vertexMap S
  fun x y => match idx x,idx y with
  | some i,some j => ((table.get i).get j).isSome
  | _,_ => false

theorem saved_ball (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) (r : ℕ) :
    savedBall E S r = rankBall E S r := by
  funext x y
  by_cases a : x ∈ S <;> by_cases b : y ∈ S <;>
    simp [savedBall,vertexMap,direct_vector,rankBall,a,b,ballBits]

def savedBlock {k} (E : Fin n → Fin n → Prop) (Q : ℕ) (d : CutNames C T k) : BlockData n k :=
  let rows := directVector fun r : Fin (Span Q+1) => savedBall E C r
  ⟨C,T,d.point,fun x y => decide (E x y),fun j =>
    if h : j < Span Q+1 then rows ⟨j,h⟩ else savedBall E C j⟩

theorem saved_block {k} (E : Fin n → Fin n → Prop) (Q : ℕ) (d : CutNames C T k) :
    savedBlock E Q d = rankBlock E d := by
  simp only [savedBlock,direct_vector,saved_ball,rankBlock]
  congr
  funext j
  split <;> rfl

def cachedDepth (s : Simple E) {r : ℕ} :
    {l : ℕ} → {S : Finset (Fin n)} → {H : PrefixRun E (3*r) l S} → SavedHistory H → ℕ
  | _,S,_,b =>
    if S.Nonempty then
      let A := rankLayout E S r
      let front := saveLayer E S r
      1 + univ.sup fun i => cachedDepth s (pushHistory s b front (savedPaths b A i) (piece_sub A i))
    else 0
termination_by _ S _ _ => S.card
decreasing_by exact (next_size _).trans_le (card_le_card (piece_sub _ _))

theorem cached_depth (s : Simple E) {H : PrefixRun E (3*r) l S} (b : SavedHistory H) :
    cachedDepth s b = rankDepth s H := by
  have tree := rank_volume s H S.card le_rfl
  generalize rankVolume s r S.card H = W at tree
  induction tree with
  | empty => rw [cachedDepth,rankDepth,ite_eq_right Finset.not_nonempty_empty,
      ite_eq_right Finset.not_nonempty_empty]
  | fork H m A p order pick V _ ih =>
    subst p A
    rw [cachedDepth,rankDepth,ite_eq_left m,ite_eq_left m]
    dsimp only
    congr 1
    apply Finset.sup_congr rfl
    intro i _
    rw [saved_paths b]
    exact ih i _

end
end SparseFO
