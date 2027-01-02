module
public import SparseFO.PanelMachine

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q k : ℕ} {P I J D R : Type}

/-- Count instruction visits. Each node has a fixed number of word
operands. A named source adds one visit for each directory comparison,
including the end marker on failure. A literal needs no search. -/
def pinVisits (addr : D → ℕ) : WirePort P D → ℕ
  | .fixed _ => 1
  | .get _ t => 1 + addr t

def gateVisits (addr : D → ℕ) : CellMux P D → ℕ
  | .wire t => 1 + pinVisits addr t
  | .mux t p q => 1 + pinVisits addr t + gateVisits addr p + gateVisits addr q

/-- The run visits both sides of every select. Each put visits its
destination cell as well as the tree producing the bit. Fetch scans all
the keys once, then visits each addressed line once. During loading a
line visit also copies each of its bits. A bank visits the port for
every job, including the ones whose answers are later discarded. -/
def panelVisits (addr : D → ℕ) (line : R → ℕ) : {P : Type} → PanelCode n D R P → ℕ
  | _,.put b l => 1 + (1 + gateVisits addr b) +
      (l.map (fun t => 1 + gateVisits addr t)).sum
  | _,.fetch keys b l => 1 + (keys.map fun t => 1 + pinVisits addr t.2).sum +
      (1 + line b) + (l.map fun t => 1 + line t).sum
  | _,.bank m jobs next => 1 + (∑ i : Fin m, (1 + panelVisits addr line (jobs i))) +
      panelVisits addr line next
  | _,.mux t p q => 1 + pinVisits addr t + panelVisits addr line p + panelVisits addr line q

def loadVisits (p : Assembly n P) := panelVisits pinScans (fun r => r.val.length) p
def runVisits (p : Loaded n P) := panelVisits (fun _ => 0) (fun _ => 0) p

theorem gate_visits {b : ℕ} (addr : D → ℕ) (h : ∀ x, addr x + 2 ≤ b)
    (p : CellMux P D) (w : 2 ≤ b) :
    gateVisits addr p + b ≤ (2*b)*cellMass p := by
  have t (z : WirePort P D) : 1 + pinVisits addr z ≤ b := by
    cases z with
    | fixed => exact w
    | get _ x => rw [pinVisits]; have := h x; omega
  induction p with
  | wire a => rw [gateVisits,cellMass]; have := t a; omega
  | mux a _ _ i j => rw [gateVisits,cellMass,mul_add]; have := t a; omega

theorem feed_visits {B : Type} (l : List B) (fee size : B → ℕ) (b : ℕ)
    (t : ∀ x, fee x ≤ b * size x) :
    (l.map fee).sum ≤ b * (l.map size).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,mul_add]
    exact Nat.add_le_add (t _) ih

theorem linear_visits {B : Type} (l : List B) (fee : B → ℕ) (b : ℕ)
    (t : ∀ x, fee x ≤ b) : (l.map fee).sum ≤ b*l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,mul_add,mul_one,add_comm _ b]
    exact Nat.add_le_add (t _) ih

theorem panel_visits {b : ℕ} (addr : D → ℕ) (line : R → ℕ)
    (h : ∀ x, addr x + 2 ≤ b) (g : ∀ x, line x + 1 ≤ b)
    (w : 2 ≤ b) (p : PanelCode n D R P) :
    panelVisits addr line p + b ≤ (4*b)*panelMass p := by
  have t (z : WirePort P D) : 1 + pinVisits addr z ≤ b := by
    cases z with
    | fixed => exact w
    | get _ x => rw [pinVisits]; have := h x; omega
  induction p with
  | put a l =>
    rw [panelVisits,panelMass,mul_add]
    have k := gate_visits addr h a w
    have u := feed_visits l (fun a => 1 + gateVisits addr a) cellMass (2*b)
      (fun x => le_trans (Nat.add_le_add_right (show 1 ≤ b by omega) _)
        (by rw [add_comm]; exact gate_visits addr h x w))
    have q : 1 ≤ b*cellMass a := by
      rw [mul_assoc] at k
      omega
    simp only [mul_assoc] at k u ⊢
    omega
  | fetch keys a l =>
    rw [panelVisits,panelMass,mul_add,mul_add]
    have u := linear_visits keys (fun t => 1 + pinVisits addr t.2) b (fun z => t z.2)
    have r := linear_visits l (fun t => 1 + line t) b (fun z => by have := g z; omega)
    have := g a
    simp only [mul_assoc]
    omega
  | @bank I m jobs next ih tail =>
    rw [panelVisits,panelMass,mul_add,mul_add,mul_sum]
    specialize tail (fun z => by cases z with
      | fixed => exact w
      | get _ x => rw [pinVisits]; have := h x; omega)
    have a : (∑ i, (1 + panelVisits addr line (jobs i))) ≤ ∑ i, 4*b*panelMass (jobs i) := by
      apply sum_le_sum
      intro i _
      have := ih i t
      omega
    omega
  | mux z _ _ i j =>
    rw [panelVisits,panelMass,mul_add]
    specialize i t
    specialize j t
    have := t z
    omega

end
end SparseFO
