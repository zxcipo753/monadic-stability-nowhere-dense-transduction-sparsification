module
public import SparseFO.RowDirectory

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q k : ℕ} {P I J D R : Type}

/-- A Boolean cell can contain a full tree of binary tests. Both
operands of a multiplexer are evaluated before the select instruction. -/
inductive CellMux (P D : Type) where
  | wire (t : WirePort P D)
  | mux (t : WirePort P D) (hi lo : CellMux P D)

def linkCell : CellMux P (PinCode n) → CellMux P ℕ
  | .wire t => .wire (portLink t)
  | .mux t p q => .mux (portLink t) (linkCell p) (linkCell q)

def evalCell (v : OpenRows P) : CellMux P ℕ → Bool
  | .wire t => portRead v t
  | .mux t p q => cond (portRead v t) (evalCell v p) (evalCell v q)

def cellMass : CellMux P D → ℕ
  | .wire _ => 2
  | .mux _ p q => cellMass p + cellMass q

/-- The minimum enabled name, with n denoting no hit. There is one
comparison per candidate, regardless of its position in the directory. -/
def minPort (v : OpenRows P) : List (Fin n × WirePort P ℕ) → ℕ
  | [] => n
  | (x,t) :: l =>
    let a := minPort v l
    cond (portRead v t) (min x.val a) a

def namedPort (t : Fin n × SourcePin n P) := (t.1,portLink t.2)

abbrev RomLine (n : ℕ) := {l : List Bool // l.length = n}

/-- Code addresses and table bodies change representation during
installation. The only index type inside a bank is a range of ports. -/
inductive PanelCode (n : ℕ) (D R : Type) : Type → Type 1 where
  | put {P : Type} (head : CellMux P D) (rest : List (CellMux P D)) : PanelCode n D R P
  | fetch {P : Type} (keys : List (Fin n × WirePort P D)) (head : R) (rest : List R) : PanelCode n D R P
  | bank {P : Type} (m : ℕ) (jobs : Fin m → PanelCode n D R P)
      (useRows : PanelCode n D R (Fin m)) : PanelCode n D R P
  | mux {P : Type} (control : WirePort P D) (hi lo : PanelCode n D R P) : PanelCode n D R P

abbrev Assembly (n : ℕ) := PanelCode n (PinCode n) (RomLine n)
abbrev Loaded (n : ℕ) := PanelCode n ℕ (Array Bool)

def fillRom (r : RomLine n) := r.val.toArray

def portVector {B : Type*} {m : ℕ} (f : Fin m → B) : Fin m → B :=
  let a := Vector.ofFn f
  fun i => a[i.val]

theorem port_vector {B : Type*} {m : ℕ} (f : Fin m → B) : portVector f = f := by
  funext i
  simp [portVector]

def loadPanel : {P : Type} → Assembly n P → Loaded n P
  | _,.put b l => .put (linkCell b) (l.map linkCell)
  | _,.fetch keys b l => .fetch (keys.map namedPort) (fillRom b) (l.map fillRom)
  | _,.bank m jobs useRows => .bank m (portVector fun i => loadPanel (jobs i)) (loadPanel useRows)
  | _,.mux t p q => .mux (portLink t) (loadPanel p) (loadPanel q)

def panelRun : {P : Type} → Loaded n P → OpenRows P → Array Bool
  | _,.put b l,v => rowImage (evalCell v b) (l.map (evalCell v))
  | _,.fetch keys b l,v =>
    let i := minPort v keys
    rowImage (rowRead b i) (l.map fun r => rowRead r i)
  | _,.bank _ jobs useRows,v =>
    let a := portVector fun i => panelRun (jobs i) v
    panelRun useRows (fun i => rowRead (a i))
  | _,.mux t p q,v => cond (portRead v t) (panelRun p v) (panelRun q v)

def panelMass : {P : Type} → PanelCode n D R P → ℕ
  | _,.put b l => cellMass b + (l.map cellMass).sum
  | _,.fetch keys _ l => 2 + keys.length + l.length
  | _,.bank m jobs useRows => 2 + (∑ i : Fin m, panelMass (jobs i)) + panelMass useRows
  | _,.mux _ p q => panelMass p + panelMass q

theorem panel_pos (p : PanelCode n D R P) : 1 ≤ panelMass p := by
  induction p with
  | put b l =>
    have h : 1 ≤ cellMass b := by
      induction b with
      | wire => rw [cellMass]; decide
      | mux _ _ _ ih jh => rw [cellMass]; omega
    rw [panelMass]; omega
  | fetch => rw [panelMass]; omega
  | bank => rw [panelMass]; omega
  | mux _ _ _ ih jh => rw [panelMass]; omega

def onPanel (v : OpenRows P) (p : Assembly n P) := panelRun (loadPanel p) v

end
end SparseFO
