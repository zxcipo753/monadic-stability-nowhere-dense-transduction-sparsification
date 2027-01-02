module
public import SparseFO.ChannelCounts

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} [Fintype (PositiveSymbols L)] {m : ℕ} (S : ℕ → SchemeData L)
    (i : ℕ) [SchemeWiring (S i)] (c : SymbolIndex L) (s : InputTape m) (x : Fin m)

def testQuestions (j : Fin (i+1)) : RealFO L Empty Empty := (LocalOK (S j).desc)

abbrev TestBank (i m : ℕ) := Fin (i+1) → Channel Empty m

def testVisits (u : TestBank i m) := ∑ j, (u j Empty.elim).2

def FindsFirst (u : TestBank i m) :=
  (u (Fin.last i) Empty.elim).1 = true ∧
    ∀ j : Fin (i+1), j.val < i → (u j Empty.elim).1 = false

omit [SchemeWiring (S i)] in
theorem finds_first {D : StructureOn L (Fin m)} {u : TestBank i m} {B : ℝ}
    (f : FirstPass S D i) (t : Responds D (testQuestions S i) u B) :
    FindsFirst i u ∧ (testVisits i u : ℝ) ≤ ((i+1:ℕ):ℝ)*B := by
  refine ⟨⟨(t _ _).1.mpr f.1,fun j h => Bool.eq_false_iff.mpr fun v =>
    (not_lt_of_ge (f.2 j ((t j Empty.elim).1.mp v))) h⟩,?_⟩
  simpa only [Fintype.card_fin,testVisits] using count_replies (fun j => (u j Empty.elim).2)
    (fun j => (t j Empty.elim).2)

variable [Fintype (L 0)]

def RealizedPrefix (v : ℕ) :=
  let G := S i
  let D := tapeModel c s x
  ∃ (a b : ℕ) (p : TestBank i m) (q : RowBank G m),
    Installations D (testQuestions S i) a p ∧ Installations D (rowQuestions G) b q ∧
    FindsFirst i p ∧
    (∀ j, j ∈ (runDirectory G q).1 ↔ ∃ y : KeptRow (rowTests G c s x), y.val.val = j) ∧
    (runDirectory G q).1.Pairwise (· < ·) ∧ channelTable G c s x q = storedTable G c s x ∧
    v = a+b+(testVisits i p + rowVisits G c s x q)

theorem realized_prefix {a b : ℕ} {p : TestBank i m} {q : RowBank (S i) m} {B : ℝ}
    (f : FirstPass S (tapeModel c s x) i)
    (h : Installations (tapeModel c s x) (testQuestions S i) a p)
    (g : Installations (tapeModel c s x) (rowQuestions (S i)) b q)
    (u : Responds (tapeModel c s x) (testQuestions S i) p B)
    (t : Responds (tapeModel c s x) (rowQuestions (S i)) q B) :
    ∃ v, RealizedPrefix S i c s x v ∧
      (v:ℝ) ≤ (a:ℝ)+b+queryCount (S i) c s x i * B := by
  obtain ⟨ok,d⟩ := finds_first S i f u
  have e := (routed_directory (S i) c s x t).1
  have w := tape_directory (S i) c s x
  refine ⟨_,⟨a,b,p,q,h,g,ok,e.symm ▸ w.1,e.symm ▸ w.2.1,routed_table _ _ _ _ t,rfl⟩,?_⟩
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add]
  apply add_le_add (le_refl _)
  have l := row_visits _ _ _ _ t
  apply (add_le_add d l).trans
  rw [← add_mul,← Nat.cast_add]
  simp only [queryCount,add_assoc,le_refl]

end
end SparseFO
