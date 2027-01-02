module
public import SparseFO.TapeTicks
public import SparseFO.TapeRun

@[expose] public section
open Function Finset
namespace SparseFO
variable {n k m : ℕ} {P D R : Type}

def tapeSetup (t : ObjectTape n) :=
  tapeTicks pinScans (fun r => r.val.length) t

def tapeQuery (t : ReadyTape n) :=
  tapeTicks (fun _ => 0) (fun _ => 0) t

def tapeCells (m : ℕ) (t : ObjectTape n) :=
  (m+1)*(n+1) + 16*(tapeSetup t+2) + 16*(tapeQuery (t.map relocate)+2)

def tapeWidth (m : ℕ) (t : ObjectTape n) := BinaryLength (5*tapeCells m t+n+1)

def installTape (m : ℕ) (t : ObjectTape n) :=
  (16*(tapeSetup t+2) + (m+1)*(n+1))*tapeWidth m t

def consultTape (m : ℕ) (t : ObjectTape n) :=
  (16*(tapeQuery (t.map relocate)+2) + (m+1)*(n+1))*tapeWidth m t

theorem tape_visits (p : Assembly n P) (f : P → ℕ) :
    16*(tapeSetup (tapeOf f p)+2) ≤ 32*(loadVisits p+2) ∧
    16*(tapeQuery ((tapeOf f p).map relocate)+2) ≤ 32*(runVisits (loadPanel p)+2) := by
  rw [tape_link,tapeSetup,tapeQuery,loadVisits,runVisits]
  have := tape_ticks pinScans (fun r : RomLine n => r.val.length) p f
  have := tape_ticks (fun _ => 0) (fun _ => 0) (loadPanel p) f
  omega

theorem tape_prices (p : Assembly n P) (m : ℕ) (f : P → ℕ) {C δ : ℝ}
    (c : 0 ≤ C) (d : 0 < δ)
    (u : (panelMass p:ℝ) ≤ C*((n:ℝ)+1)^(1+δ)) :
    let t := tapeOf f p
    let A := 1536*C+(m+1:ℝ)
    (tapeCells m t:ℝ) ≤ A*((n:ℝ)+1)^(2+δ) ∧
    ((16*(tapeQuery (t.map relocate)+2)+(m+1)*(n+1):ℕ):ℝ) ≤ A*((n:ℝ)+1)^(1+δ) := by
  intro t A
  have l := Real.rpow_le_rpow_of_exponent_le (by simp : (1:ℝ) ≤ n+1)
    (by linarith : (1:ℝ)+δ ≤ 2+δ)
  obtain ⟨_,h,g⟩ := panel_prices p c u
  obtain ⟨x,y⟩ := tape_visits p f
  have r := (Nat.cast_le (α := ℝ) |>.mpr x).trans h
  have s := (Nat.cast_le (α := ℝ) |>.mpr y).trans g
  have b := Real.self_le_rpow_of_one_le (by simp : (1:ℝ) ≤ n+1) (by linarith : (1:ℝ) ≤ 1+δ)
  have z := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (m:ℝ)+1)
  have w := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (m:ℝ)+1)
  have y' := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 768*C)
  dsimp only [t,A,tapeCells] at *
  push_cast at *
  constructor
  · linarith
  linarith [show 0 ≤ C*((n:ℝ)+1)^(1+δ) by positivity]

end SparseFO
