module
public import SparseFO.FileCompiler

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Encodable (Σ n, L n)] (c : SymbolIndex L)

/-- Read a unary reply on a sequential tape. A delimiter seen while
skipping an earlier reply resets the local counter. -/
def scanReply : List Bool → ℕ → ℕ → ℕ
  | [],_,_ => 0
  | true::rest,i,t => scanReply rest i (t+1)
  | false::_,0,t => t
  | false::rest,j+1,_ => scanReply rest j 0

theorem scan_ticks (k : ℕ) (s : List Bool) (i t : ℕ) :
    scanReply (unaryTrack k ++ s) i t = scanReply (false::s) i (t+k) := by
  induction k generalizing t with
  | zero => simp [unaryTrack]
  | succ k ih =>
    rw [show unaryTrack (k+1) ++ s = true::(unaryTrack k ++ s) by
      simp [unaryTrack,List.replicate_succ],scanReply,ih,show t+1+k = t+(k+1) by omega]

def printReplies (b : ℕ → ℕ) (m : ℕ) :=
  (List.range m).flatMap fun i => unaryTrack (b i)

theorem scan_words (l : List ℕ) (b : ℕ → ℕ) {i : ℕ} (h : i < l.length) :
    scanReply (l.flatMap (fun j => unaryTrack (b j))) i 0 = b l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih =>
    rw [List.flatMap_cons,scan_ticks]
    cases i with
    | zero => simp [scanReply]
    | succ i => simpa [scanReply] using ih (i := i) (by simpa using h)

theorem read_replies (b : ℕ → ℕ) {i m : ℕ} (h : i < m) :
    scanReply (printReplies b m) i 0 = b i := by
  have eq := scan_words (List.range m) b (i := i) (by simpa using h)
  rw [List.getElem_range] at eq
  exact eq

def tryCode (z : ℕ → FormulaCode) (word : List Bool) (j : ℕ) :=
  runCodes c (fun i => scanReply word i 0) z j

theorem tape_replay (z : ℕ → FormulaCode) (b : ℕ → ℕ) {j m : ℕ} (h : StageLimit j ≤ m) :
    tryCode c z (printReplies b m) j = runCodes c b z j :=
  stage_replay _ _ _ _ _ (fun _ lt => read_replies b (lt_of_lt_of_le lt h))

def firstRecorded (f : ℕ → Option ℕ) : ℕ → Option ℕ
  | 0 => f 0
  | t+1 => match firstRecorded f t with
    | none => f (t+1)
    | some j => some j

theorem first_absent (f : ℕ → Option ℕ) {t : ℕ} (h : ∀ i ≤ t, f i = none) :
    firstRecorded f t = none := by
  induction t with
  | zero => exact h _ le_rfl
  | succ t ih =>
    rw [firstRecorded,ih (fun i l => h _ (Nat.le_succ_of_le l))]
    exact h _ le_rfl

theorem first_found (f : ℕ → Option ℕ) {t j : ℕ}
    (h : ∀ i < t, f i = none) (hit : f t = some j) {m} (le : t ≤ m) :
    firstRecorded f m = some j := by
  induction le with
  | refl =>
    cases t with
    | zero => exact hit
    | succ t =>
      rw [firstRecorded,first_absent f (fun i l => h i (Nat.lt_succ_of_le l))]
      exact hit
  | step _ ih => rw [firstRecorded,ih]

end SparseFO
