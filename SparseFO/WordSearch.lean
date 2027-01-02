module
public import SparseFO.WordMarker

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w)

def attemptProg (i : ℕ) := testProg c (generatedPrefix c a i)

def sequenceProg : ℕ → ℕ → Prog
  | 0,_ => .lit 0
  | k+1,j => .branch (attemptProg c a j) (pageProg (UniversalSchedule a j) c j)
    (sequenceProg k (j+1))

def fixedImage (k : ℕ) := (withMarker L (pageProg (UniversalSchedule a k) c k)).bits
def localImage (k : ℕ) := (withMarker L (sequenceProg c a (k+1) 0)).bits

def imageLimits (k : ℕ) :=
  (fileLimit (dataBudget L w) (fixedImage c a k),fileLimit (dataBudget L w) (localImage c a k))

variable (x : Fin m) (D : InputFamily L m)

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem attempt_prog (e : x.val = 0) (j : ℕ) :
    testHead ((attemptProg c a j).eval m (dataFiles D) []) = true ↔
      PassesAt (UniversalSchedule a) (inputFamily D) j := by
  rw [attemptProg,test_prog D x c e,testHead,List.headD_cons,generated_check,sourceTable,load_correct]

theorem sequence_prog (e : x.val = 0) {i : ℕ}
    (ok : FirstPass (UniversalSchedule a) (inputFamily D) i) (k j : ℕ)
    (lo : j ≤ i) (hi : i < j+k) :
    (sequenceProg c a k j).eval m (dataFiles D) [] =
      (pageProg (UniversalSchedule a i) c i).eval m (dataFiles D) [] := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [sequenceProg,Prog.eval]
    split
    next h =>
      have l := ok.2 _ ((attempt_prog c a x D e _).mp h)
      rw [le_antisymm lo l]
    next h =>
      rw [attempt_prog c a x D e] at h
      have ne : j ≠ i := by rintro rfl; exact h ok.1
      exact ih (j+1) (by omega) (by omega)

theorem fixed_word (e : x.val = 0) (k : ℕ) :
    PortReport (UniversalSchedule a k) c x D k
      (imageValue m (dataFiles D) (fixedImage c a k)).reverse := by
  rw [fixedImage,nonempty_image x,← image_value]
  exact page_report _ _ _ _ e _

theorem local_word (e : x.val = 0) {i k : ℕ} (h : FirstPass (UniversalSchedule a) (inputFamily D) i)
    (l : i ≤ k) :
    PortReport (UniversalSchedule a i) c x D i (imageValue m (dataFiles D) (localImage c a k)).reverse := by
  rw [localImage,nonempty_image x,sequence_prog c a x D e h _ 0 (by omega) (by omega),← image_value]
  exact page_report _ _ _ _ e _

theorem image_prices (k : ℕ) :
    fileTime m (dataFiles D) (fixedImage c a k) ≤ (imageLimits c a k).1.atSize m ∧
    fileTime m (dataFiles D) (localImage c a k) ≤ (imageLimits c a k).2.atSize m :=
  ⟨file_time (data_space a D) _,file_time (data_space a D) _⟩

theorem all_images (e : x.val = 0) :
    ∃ i, FirstPass (UniversalSchedule a) (inputFamily D) i ∧
      ∀ k ≥ i, PortReport (UniversalSchedule a i) c x D i
        (imageValue m (dataFiles D) (localImage c a k)).reverse := by
  have h := code_index c a x D
  exact ⟨_,h,fun _ u => local_word c a x D e h u⟩

end SparseFO
