module
public import SparseFO.GraphEvaluation
public import SparseFO.CompiledWindows
public import SparseFO.PhysicalHandoff

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m k : ℕ} {I A P : Type} [Fintype I] [Fintype A] [Encodable I] [Encodable A]

def scatterPin (fixed : MarkInput n P) (pos : Fin m → Fin n) :
    P ⊕ WindowLabels I A → Fin n → EndpointBit
  | .inl j,i => .fixed (fixed j i)
  | .inr j,i =>
    match findSource pos (some i) with
    | some x => endpoint j x
    | none => .fixed false

def scatterMarks (fixed : MarkInput n P) (pos : Fin m → Fin n)
    (M : WindowLabels I A → Finset (Fin m)) : MarkInput n (P ⊕ WindowLabels I A)
  | .inl j,i => fixed j i
  | .inr j,i => decide (i ∈ (M j).image pos)

theorem scatter_pin (fixed : MarkInput n P) {pos : Fin m → Fin n} (h : Injective pos)
    {p : BitStore} {a : A → Finset (Fin m)} (u : SourceMarks p a)
    (l v : ℕ) (j : P ⊕ WindowLabels I A) (i : Fin n) :
    (scatterPin fixed pos j i).eval p l v = scatterMarks fixed pos (windowMarks l v a) j i := by
  cases j with
  | inl => rfl
  | inr j =>
    apply Bool.eq_iff_iff.mpr
    simp only [scatterPin,scatterMarks,decide_eq_true_eq,mem_image]
    cases e : findSource pos (some i) with
    | none =>
      refine ⟨by simp [EndpointBit.eval],?_⟩
      rintro ⟨x,_,rfl⟩
      have t := (find_source h (some (pos x)) x).mpr rfl
      simp [e] at t
    | some x =>
      have z := Option.some.inj ((find_source h _ _).mp e)
      rw [z]
      simp only [endpoint_bit u,h.eq_iff,exists_eq_right]

theorem scatter_program (f : P ⊕ WindowLabels I A ≃ Fin k) (fixed : MarkInput n P)
    {pos : Fin m → Fin n} (h : Injective pos)
    {p : BitStore} {a : A → Finset (Fin m)} (u : SourceMarks p a) (l v : ℕ) :
    paintProgram p l v (printCopies f (scatterPin fixed pos)) =
      storeMarks f (scatterMarks fixed pos (windowMarks l v a)) := by
  simp only [paintProgram,printCopies,storeMarks,List.map_map,comp_def,scatter_pin fixed h u]

def positionVisits (pos : Fin m → Fin n) (y : Fin n) : List (Fin m) → ℕ
  | [] => 1
  | i::t => if y = pos i then 1 else 1+positionVisits pos y t

theorem position_visits (pos : Fin m → Fin n) (y : Fin n) (l : List (Fin m)) :
    positionVisits pos y l ≤ l.length+1 := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih => rw [positionVisits,List.length_cons]; split <;> omega

def scatterVisits (pos : Fin m → Fin n) (k : ℕ) :=
  k*(1+∑ i, (positionVisits pos i (List.finRange m)+1))

theorem scatter_visits (pos : Fin m → Fin n) (k : ℕ) :
    scatterVisits pos k ≤ k*(1+n*(m+2)) := by
  have h (i : Fin n) : positionVisits pos i (List.finRange m)+1 ≤ m+2 := by
    simpa using Nat.succ_le_succ (position_visits pos i (List.finRange m))
  have u := query_sum h
  rw [Fintype.card_fin] at u
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left u _)

end SparseFO
