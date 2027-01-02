module
public import SparseFO.PanelBound
public import SparseFO.PanelInstall
public import SparseFO.Synthesis

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q k : ℕ} {P I J D R : Type}

def finishPanel (x₀ : Fin n) (p : Assembly n P) : Assembly n P :=
  let read := fun x : Fin n => CellMux.wire (bankTap () univ x)
  joinBank (fun _ : Unit => p) (.put (read x₀) ((List.finRange n).map read))

theorem finish_read (v : OpenRows P) (x₀ : Fin n) (p : Assembly n P) :
    onPanel v (finishPanel x₀ p) = rowImage (rowRead (onPanel v p) (pinOffset (pinAt univ x₀)))
      ((List.finRange n).map (fun x => rowRead (onPanel v p) (pinOffset (pinAt univ x)))) := by
  rw [finishPanel]
  dsimp only
  rw [join_read]
  conv => lhs; rw [onPanel,loadPanel,panelRun]
  simp only [List.map_map,comp_def,linkCell,evalCell,bank_read]

theorem finish_mass (x₀ : Fin n) (p : Assembly n P) :
    panelMass (finishPanel x₀ p) = 2 + panelMass p + 2*(n+1) := by
  have e (l : List (Fin n)) :
      (l.map (fun x => cellMass (CellMux.wire (bankTap () univ x)))).sum = 2*l.length := by
    induction l with
    | nil => simp
    | cons x l ih => rw [List.map_cons,List.sum_cons,cellMass,ih,List.length_cons]; omega
  unfold finishPanel
  dsimp only
  rw [join_mass (J := Unit),panelMass,cellMass,List.map_map]
  simp only [comp_def,e,List.length_finRange]
  simp; omega

def writeAnswers (p : GraphQuestion P k) (g : MarkProgram n Q P) : Assembly n P :=
  if t : 0 < n then
    finishPanel ⟨0,t⟩ (lowerRows ⟨0,t⟩ g univ (externalPins n P))
  else .put (.wire (.fixed (emptyQuestion p))) []

def answerAt (row : Array Bool) (b : Fin k → Fin n) :=
  rowRead row (if h : 0 < k then (b ⟨0,h⟩).val+1 else 0)

theorem read_image (x₀ : Fin n) (f : Fin n → Bool) (b : Fin k → Fin n) :
    answerAt (rowImage (f x₀) ((List.finRange n).map f)) b =
      f (if h : 0 < k then b ⟨0,h⟩ else x₀) := by
  rw [answerAt,rowRead,rowImage]
  split
  next h => simp [(b ⟨0,h⟩).isLt]
  rfl

theorem written_answers (p : GraphQuestion P k) (g : MarkProgram n Q P)
    (a : MarkInput n P) (b : Fin k → Fin n) :
    answerAt (onPanel (externalRows a) (writeAnswers p g)) b = readAll p g a b := by
  rw [writeAnswers,readAll]
  split
  · rw [finish_read]
    simp only [lower_rows,external_signals]
    exact read_image _ _ b
  next h =>
    have z : ¬ 0 < k := fun u => h (Nat.zero_lt_of_lt (b ⟨0,u⟩).isLt)
    rw [answerAt,dite_eq_right z]
    rfl

theorem output_mass (p : GraphQuestion P k) {g : MarkProgram n Q P} {u}
    (fit : FitsRows g univ u) :
    panelMass (writeAnswers p g) ≤ 4*(arrayWork g n+n+1) := by
  rw [writeAnswers]
  split
  next t =>
    rw [finish_mass]
    have h := lower_bound ⟨0,t⟩ fit (externalPins n P)
    rw [card_univ,Fintype.card_fin] at h
    omega
  rw [panelMass,cellMass,List.map_nil,List.sum_nil]
  omega

end
end SparseFO
