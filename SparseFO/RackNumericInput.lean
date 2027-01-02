module
public import SparseFO.RackQuestionCode

@[expose] public section
open Function Finset
namespace SparseFO

open Encodable
variable {L : ℕ → Type} [ShelfKeys L] {K : Structures L} (b : ℕ → ℕ)

/-- Entry (n,j) bounds the tests numbered by j in the language with n
extra unary predicates. It applies regardless of the sizes of those
predicates. The slots are the same ones as for the printed compiler. -/
def ValidLadders (K : Structures L) (b : ℕ → ℕ) :=
  ∀ n j (X : Type) (D : StructureOn L X), K _ D → ∀ M,
    ¬ Ladder (Evaluate D (TestNumber L (Fin n) (Fin 1 ⊕ Fin 1) j) M) (b (querySlot n j)+1)

theorem valid_replies (h : LadderBook L)
    (sub : ∀ X D, K X D → Nonempty X → Gamma h X D) : ValidLadders K (QueryReplies h) := by
  intro n j X D mem M
  rw [slot_reply]
  rintro ⟨a,c,u⟩
  exact (sub _ _ mem ⟨a 0 0⟩).2 (Fin n) (TestNumber L _ _ j) M ⟨a,c,u⟩

theorem valid_ladders (fin : ∀ X D, K X D → Finite X) (low : HalfStable K) :
    ∃ b, ValidLadders K b := by
  obtain ⟨h,g⟩ := stable_envelope (half_to_bounds fin low)
  exact ⟨_,valid_replies h (fun _ _ m e => g _ _ e m)⟩

def askSlot {P : Type} [Fintype P] [Encodable P] {f : RealFO L P Bool} (w : Wiring f) :=
  querySlot (Fintype.card P) (encode (packTest w fintypeEquivFin
    (EndPair (.inl 0) (.inr 0) : Bool → Fin 1 ⊕ Fin 1)))

def numericPrices (L : ℕ → Type) [ShelfKeys L] (b : ℕ → ℕ) : WiredBounds L :=
  fun _ _ _ _ w => b (askSlot w)

theorem numeric_prices (valid : ValidLadders K b) : Controls K (numericPrices L b) := by
  rintro P _ _ f w X _ D mem M ⟨a,c,u⟩
  let e : P ≃ Fin (Fintype.card P) := fintypeEquivFin
  let t := (EndPair (.inl 0) (.inr 0) : Bool → Fin 1 ⊕ Fin 1)
  let j := encode (packTest w e t)
  apply valid (Fintype.card P) j X D mem (M ∘ e.symm)
  refine ⟨fun i _ => a i,fun i _ => c i,?_⟩
  intro i k
  have z := u i k
  have v : Sum.elim (fun _ : Fin 1 => a i) (fun _ : Fin 1 => c k) ∘ t =
      EndPair (a i) (c k) := funext fun r => by cases r <;> rfl
  have m : (M ∘ e.symm) ∘ e = M := by funext r; simp
  unfold Evaluate TestNumber j
  rw [from_number,pack_test,m,v]
  exact z

variable {k : ℕ} (a : Fits L (k+1)) {p : Bare L Empty} (w : Wiring p)

/-- Numerical output of the time-bound procedure. Only the integer
precision, word exponent, vocabulary, sentence, and ladder oracle occur. -/
def timeConstant (q d : ℕ) :=
  let j := nextPrecision (k+3) d
  wordCoefficient q j (allRates a w (numericPrices L b) j)

def outputConstant (d : ℕ) := outputRate a (numericPrices L b) d

def selectedCut := cutNumber a (numericPrices L b)

def excludedOrder (r : ℕ) := banNumber a (numericPrices L b) r

def compiledReader := SharedReader (WithEmpty (UniversalSchedule a)) (selectedCut b a + 1)

end SparseFO
