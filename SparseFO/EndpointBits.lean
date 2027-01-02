module
public import SparseFO.TapeEvaluation
public import SparseFO.WordRows
public import SparseFO.PrefixTranscript

@[expose] public section
open Function Finset
namespace SparseFO
open Encodable
variable {I A : Type} [Fintype I] [Fintype A] [Encodable I] [Encodable A] {m : ℕ}

/-- A numeric comparison on one boundary of a half-open interval.
The quotient and coordinate divisors are shared constants of the
description and the original domain size. -/
inductive EndpointBit where
  | fixed (value : Bool)
  | source (slot vertex : ℕ)
  | tag (upper equal : Bool) (limit block number : ℕ)
  | digit (upper equal : Bool) (limit block place base vertex : ℕ)

def boundaryBit (equal : Bool) (x y : ℕ) := if equal then decide (x=y) else decide (x<y)

def EndpointBit.eval (p : BitStore) (l u : ℕ) : EndpointBit → Bool
  | .fixed value => value
  | .source j i => readStore p j i
  | .tag upper equal limit block number =>
    let k := if upper then u else l
    if k < limit then boundaryBit equal number (k / block) else true
  | .digit upper equal limit block place base vertex =>
    let k := if upper then u else l
    if k < limit then boundaryBit equal vertex ((k % block / place) % base) else true

def EndpointBit.steps (l u : ℕ) : EndpointBit → ℕ
  | .fixed _ => 2
  | .source _ _ => 4
  | .tag upper _ limit _ _ => if (if upper then u else l) < limit then 7 else 4
  | .digit upper _ limit _ _ _ _ => if (if upper then u else l) < limit then 9 else 4

theorem endpoint_steps (l u : ℕ) (q : EndpointBit) : q.steps l u ≤ 9 := by
  cases q <;> simp only [EndpointBit.steps] <;> try split_ifs
  all_goals decide

def endpoint (j : WindowLabels I A) (x : Fin m) : EndpointBit :=
  let b := m^Fintype.card A
  let lim := Fintype.card I * b
  match j with
  | .inr a => .source (fintypeEquivFin a).val x.val
  | .inl (s,t,.inl i) => .tag s t lim b (fintypeEquivFin i).val
  | .inl (s,t,.inr a) => .digit s t lim b (m^(fintypeEquivFin a).rev.val) m x.val

def SourceMarks (p : BitStore) (f : A → Finset (Fin m)) :=
  ∀ a (x : Fin m), readStore p (fintypeEquivFin a).val x.val = true ↔ x ∈ f a

theorem endpoint_bit {p : BitStore} {f : A → Finset (Fin m)}
    (h : SourceMarks p f) (l u : ℕ) (j : WindowLabels I A) (x : Fin m) :
    (endpoint j x).eval p l u = true ↔ x ∈ windowMarks l u f j := by
  rcases j with ⟨s,t,r⟩|a
  · let k := if s then u else l
    by_cases v : k < Fintype.card I*m^Fintype.card A
    · let i : Fin (Fintype.card I*m^Fintype.card A) := ⟨k,v⟩
      have g : (fintypeEquivFin (radixOrder I A m i).1).val = k / m^Fintype.card A := by
        rw [radix_tag,Equiv.apply_symm_apply]; rfl
      have d (a : A) : ((radixOrder I A m i).2 a).val =
          k % m^Fintype.card A / m^(fintypeEquivFin a).rev.val % m := rfl
      have tag (a : Prop) [Decidable a] : x ∈ (if a then (univ : Finset (Fin m)) else ∅) ↔ a := by
        split <;> simp_all
      have cap : (if s then u else l) < Fintype.card I*m^Fintype.card A := v
      dsimp only [i,k] at g d
      cases t <;> cases r <;>
        simp only [endpoint,EndpointBit.eval,boundaryBit,windowMarks,cutSets,Sum.elim_inl,cap,↓reduceDIte,
          ↓reduceIte,decide_eq_true_eq,mem_filter,mem_univ,true_and,mem_singleton,tag,Fin.lt_def,
          ← Fin.val_inj,g,d] <;> simp
    dsimp only [k] at *
    cases r <;> simp [endpoint,EndpointBit.eval,windowMarks,cutSets,v]
  exact h a x

end SparseFO
