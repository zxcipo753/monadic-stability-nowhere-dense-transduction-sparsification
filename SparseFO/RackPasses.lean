module
public import SparseFO.RackEndToEnd

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {m n k : ℕ}

def packetEntries (D : InputFamily L m) :=
  ∑ r : SymbolSet L, (relationRows (D r)).length

theorem packet_entries (D : InputFamily L m) : packetEntries D ≤ denseEntries L m := by
  apply sum_le_sum
  intro s _
  cases D s with
  | dense => simp [relationRows]
  | listed l h => simpa only [relationRows,List.length_map] using tuple_entries l h

theorem batch_entries (a : Fits L (k+1)) {t : ℕ} (mt : m ≤ t) (big : 0 < t) :
    denseEntries L m ≤ Fintype.card (SymbolSet L)*t^(k+2) := by
  have h (s : SymbolSet L) : m^s.1 ≤ t^(k+2) :=
    (Nat.pow_le_pow_left mt _).trans (Nat.pow_le_pow_right big (letter_width a s))
  exact (sum_le_sum (s := univ) (fun s _ => h s)).trans (by simp)

omit [ShelfKeys L] in
theorem body_fits (a : Fits L (k+1)) {T : Type} :
    Fits (StepSymbol L T) (k+1) := by
  intro n r
  cases k with
  | zero =>
    have lt := step_arity (by decide : 3 ≤ 3) (fun j u => (two_fits a j u).trans
      (by decide : 2 ≤ 3)) r
    omega
  | succ k => exact (lower_fits a n r).trans (by omega)

theorem pass_ceil {m v x y p q r z s : ℕ} (a : p ≤ x*(m+1+2)^(k+2))
    (b : q ≤ x*(m+1+2)^(k+2)) (c : r ≤ x*(m+1+2)^(k+2))
    (d : z ≤ y*(v+3)^(k+2)) (e : s ≤ v*(m+1)+1) :
    (k+1+2)*(2*p+2*q+r+z+s+1) ≤
      16*(k+1+2)*(x+y+1)*((m+1+2)^(k+2)+(v+3)^(k+2)) := by
  let u := (m+1+2)^(k+2)
  let w := (v+3)^(k+2)
  have i : (m+1+2)^2 ≤ u := Nat.pow_le_pow_right (by omega) (by omega)
  have j : (v+3)^2 ≤ w := Nat.pow_le_pow_right (by omega) (by omega)
  have h : v*(m+1)+2 ≤ u+w := by
    rcases le_total v (m+1) with le|le
    · nlinarith [Nat.mul_le_mul_right (m+1) le]
    nlinarith [Nat.mul_le_mul_left v le]
  rw [show 16*(k+1+2)*(x+y+1) = (k+1+2)*(16*(x+y+1)) by ring,mul_assoc]
  apply Nat.mul_le_mul_left
  change 2*p+2*q+r+z+s+1 ≤ 16*(x+y+1)*(u+w)
  change p ≤ x*u at a
  change q ≤ x*u at b
  change r ≤ x*u at c
  change z ≤ y*w at d
  nlinarith [Nat.zero_le (x*w),Nat.zero_le (y*u)]

/-- Input records, two normalizations, the smaller prefix,
the dense extension and inverse-address searches. -/
def passCells (a : Fits L (k+1)) (D : InputFamily L (m+1)) (q : RackOutput a m) :=
  let T := rackTags a q.1
  letI := extensionKeys L T
  (k+1+2)*(2*packetEntries D + 2*denseEntries L (m+1) + denseEntries L m +
    denseEntries (StepSymbol L T) (q.2.size+1) + (q.2.size*(m+1)+1) + 1)

theorem pass_cells (a : Fits L (k+1)) (D : InputFamily L (m+1)) (q : RackOutput a m) :
    passCells a D q ≤ tablePass a q := by
  let T := rackTags a q.1
  let _ := extensionKeys L T
  have old := batch_entries a (by omega : m+1 ≤ m+1+2) (by omega)
  have sub := batch_entries a (by omega : m ≤ m+1+2) (by omega)
  have child := batch_entries (body_fits (T := T) a)
    (by omega : q.2.size+1 ≤ q.2.size+3) (by omega)
  exact pass_ceil ((packet_entries D).trans old) old sub child le_rfl

end SparseFO
