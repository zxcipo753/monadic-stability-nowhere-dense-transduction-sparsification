module
public import SparseFO.IntervalTape

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G]
    {m : ℕ} (c : SymbolIndex L) (s : InputTape m) (x : Fin m)

abbrev keptCount := Fintype.card (KeptRow (rowTests G c s x))
abbrev portCount := Fintype.card (Vertex G.labels (KeptRow (rowTests G c s x)))
noncomputable def portEdges := EdgeNumber ((portHost G c s x).binary ()) univ
def dataCount := Fintype.card (G.tags ⊕ G.marks)

def queryCount (i : ℕ) [Fintype (L 0)] :=
  i+1 + (tapeDirectory G c s x).2 + dataCount G * keptCount G c s x +
  Fintype.card (L 0) + ∑ b, linkCalls (tapeNeighbor G c s x) b

theorem kept_count : keptCount G c s x ≤ portCount G c s x :=
  Fintype.card_le_of_injective (Vertex.base (B := G.labels)) (by
    intro i j e; cases e; rfl)

theorem stored_count (b : G.labels) :
    trueLinks (tapeNeighbor G c s x) b ≤ 2*portEdges G c s x+1 := by
  have t := links_in_graph (tapeNeighbor G c s x) (storedTable G c s x)
    (fun _ _ _ => rfl) b
  unfold portEdges EdgeNumber
  exact t.trans ((show ∀ k : ℕ, k ≤ 2*(k/2)+1 from by intro; omega) _)

theorem cost_arithmetic (i z u v b h e : ℕ) :
    i+1 + (1+2*h*v) + u*v + z + b*(v+2*h*(2*e+1)) ≤
      (i+z+u+5*b+4)*(h+1)*(v+e+1) := by
  nlinarith [Nat.zero_le (i*h*v), Nat.zero_le (u*h*e), Nat.zero_le (b*h*e),
    Nat.zero_le (i*h*e),Nat.zero_le (z*h*e),Nat.zero_le (z*h*v),
    Nat.zero_le (u*h*v),Nat.zero_le (b*h*v)]

theorem query_sum {B : Type} [Fintype B] {f : B → ℕ} {k : ℕ} (h : ∀ b, f b ≤ k) :
    ∑ b, f b ≤ Fintype.card B*k := by
  rw [← card_univ,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun b _ => h b

def queryFactor [Fintype (L 0)] (i : ℕ) :=
  i + Fintype.card (L 0) + dataCount G + 5*Fintype.card G.labels + 4

theorem query_count [Fintype (L 0)] (i : ℕ) :
    queryCount G c s x i ≤ queryFactor G i * (probeHeight (rowTotal G m)+1) *
      (portCount G c s x + portEdges G c s x + 1) := by
  have t := kept_count G c s x
  have ub := (tape_directory G c s x).2.2.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ t) _)
  have links : (∑ b, linkCalls (tapeNeighbor G c s x) b) ≤
      Fintype.card G.labels * (portCount G c s x +
        2*probeHeight (rowTotal G m)*(2*portEdges G c s x+1)) := by
    exact query_sum fun b =>
      (link_calls _ (tape_rows_correct G c s x) (tape_invariant G c s x) b).trans
        (Nat.add_le_add t (Nat.mul_le_mul_left _ (stored_count G c s x b)))
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left ub _) (Nat.mul_le_mul_left _ t)) (le_refl _)) links).trans
      (cost_arithmetic _ _ _ _ _ _ _)

end SparseFO
