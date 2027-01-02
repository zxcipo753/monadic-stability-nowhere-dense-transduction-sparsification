module
public import SparseFO.TrialStop

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w)

def tryFiles : ℕ → ℕ → TrialTape
  | 0,_ => .stop
  | t+1,j => .test (attemptProg c a j).bits (pageProg (UniversalSchedule a j) c j).bits
    (tryFiles t (j+1))

def searchFiles (k : ℕ) :=
  TrialTape.test (Prog.op .eq .size (.lit 0)).bits (markerProg L).bits (tryFiles c a (k+1) 0)

theorem try_frames (t j : ℕ) : (tryFiles c a t j).frames = t := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih => rw [tryFiles,TrialTape.frames,ih]

theorem search_frames (k : ℕ) : (searchFiles c a k).frames = k+2 := by
  rw [searchFiles,TrialTape.frames,try_frames]

theorem try_prefix (t j k : ℕ) :
    (tryFiles c a (t+k) j).bytes =
      (tryFiles c a t j).bytes ++ (tryFiles c a k (j+t)).bytes := by
  induction t generalizing j with
  | zero => rw [Nat.zero_add,Nat.add_zero]; rfl
  | succ t ih =>
    rw [Nat.succ_add,tryFiles,tryFiles,TrialTape.bytes,TrialTape.bytes,ih]
    simp only [List.append_assoc,show j+1+t=j+(t+1) by omega]

theorem files_prefix {t k : ℕ} (h : t ≤ k) :
    (searchFiles c a k).bytes = (searchFiles c a t).bytes ++
      (tryFiles c a (k-t) (t+1)).bytes := by
  simp only [searchFiles,TrialTape.bytes,List.append_assoc]
  rw [show k+1 = t+1+(k-t) by omega,try_prefix,Nat.zero_add]

variable (D : InputFamily L m)

theorem try_value (t j : ℕ) :
    (tryFiles c a t j).eval m (dataFiles D) = (sequenceProg c a t j).eval m (dataFiles D) [] := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [tryFiles,TrialTape.eval,sequenceProg,Prog.eval,image_value,image_value,ih]

theorem search_value (k : ℕ) :
    (searchFiles c a k).eval m (dataFiles D) = imageValue m (dataFiles D) (localImage c a k) := by
  rw [searchFiles,TrialTape.eval,image_value,image_value,try_value,localImage,image_value,
    withMarker]; rfl

theorem try_hit (x : Fin m) (z : x.val = 0) (i : ℕ)
    (h : PassesAt (UniversalSchedule a) (inputFamily D) i) (t j : ℕ) (lo : j ≤ i) (hi : i < j+t) :
    (tryFiles c a t j).hit m (dataFiles D) = true := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    rw [tryFiles,TrialTape.hit,Bool.or_eq_true,image_value,attempt_prog c a x D z]
    by_cases e : j = i
    · exact .inl (e.symm ▸ h)
    exact .inr (ih _ (by omega) (by omega))

theorem search_hit (x : Fin m) (z : x.val = 0) {i k : ℕ}
    (h : PassesAt (UniversalSchedule a) (inputFamily D) i) (l : i ≤ k) :
    (searchFiles c a k).hit m (dataFiles D) = true := by
  rw [searchFiles,TrialTape.hit,Bool.or_eq_true]
  exact .inr (try_hit c a D x z i h _ _ (by omega) (by omega))

end SparseFO
