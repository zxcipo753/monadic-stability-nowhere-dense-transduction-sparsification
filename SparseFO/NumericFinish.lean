module
public import SparseFO.NumericScan

@[expose] public section
open Finset Function
namespace SparseFO
variable {n k : ℕ} {P : Type}

def numericFinish (x₀ : Fin n) (p : Assembly n P) : Assembly n P :=
  let read := fun x : Fin n => CellMux.wire (namedTap oneBinder () univ x)
  namedBank oneBinder (fun _ : Unit => p) (.put (read x₀) ((List.finRange n).map read))

theorem numeric_finish (v : OpenRows P) (x₀ : Fin n) (p : Assembly n P) :
    onPanel v (numericFinish x₀ p) = rowImage (rowRead (onPanel v p) (pinOffset (pinAt univ x₀)))
      ((List.finRange n).map (fun x => rowRead (onPanel v p) (pinOffset (pinAt univ x)))) := by
  rw [numericFinish]
  dsimp only
  rw [named_bank]
  conv => lhs; rw [onPanel,loadPanel,panelRun]
  simp only [List.map_map,comp_def,linkCell,evalCell,named_read]

theorem numeric_output_mass (x₀ : Fin n) (p : Assembly n P) :
    panelMass (numericFinish x₀ p) = 2 + panelMass p + 2*(n+1) := by
  have e (l : List (Fin n)) :
      (l.map (fun x => cellMass (CellMux.wire (namedTap oneBinder () univ x)))).sum = 2*l.length := by
    induction l with
    | nil => simp
    | cons x l ih => rw [List.map_cons,List.sum_cons,cellMass,ih,List.length_cons]; omega
  unfold numericFinish
  dsimp only
  rw [named_mass,panelMass,cellMass,List.map_map]
  simp only [comp_def,e,List.length_finRange]
  simp; omega


def readDepth (n : ℕ) (g : BitStore) (p : GraphQuestion P k) :=
  (graphWalk n g (Radius (emitQuestion p).1)).1

def fieldSize (p : GraphQuestion P k) (d : ℕ) :=
  let z := emitQuestion p
  20 + countRecipe (z.2 d) + (d+1)*(3*Radius z.1+2) - 2

def buildPanel (n : ℕ) (g : BitStore) (p : GraphQuestion P k) (d : ℕ)
    (c : BinderFiles ((emitQuestion p).2 d)) : Assembly n P :=
  if t : 0 < n then
    let x : Fin n := ⟨0,t⟩
    numericFinish x (numericScan g (fieldSize p d) x ((emitQuestion p).2 d)
      c Fin.elim0 (bitRow fun _ : Fin n => true) (externalPins n P))
  else .put (.wire (.fixed (emptyQuestion p))) []

end SparseFO
