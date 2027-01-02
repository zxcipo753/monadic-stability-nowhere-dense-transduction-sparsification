module
public import SparseFO.BitForks
public import SparseFO.RowStorage

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section
variable {n : ℕ} {P I : Type}

/-- The name lists are shared read-only inputs of the assembler. Entry
zero in every result row is the broadcast cell. -/
inductive PinCode (n : ℕ) where
  | input (x : Fin n)
  | named (xs : List (Fin n)) (bounded : xs.length ≤ n) (x : Fin n)

def slotSearch (x : Fin n) : List (Fin n) → ℕ
  | [] => 0
  | y::l => if x = y then 1 else
      match slotSearch x l with
      | 0 => 0
      | k+1 => k+2

def slotVisits (x : Fin n) : List (Fin n) → ℕ
  | [] => 1
  | y::l => if x = y then 1 else 1 + slotVisits x l

theorem slot_visits (x : Fin n) (l : List (Fin n)) : slotVisits x l ≤ l.length + 1 := by
  induction l with
  | nil => exact le_rfl
  | cons y l ih => rw [slotVisits,List.length_cons]; split <;> omega

def pinOffset : PinCode n → ℕ
  | .input x => x.val
  | .named l _ x => slotSearch x l

def pinScans : PinCode n → ℕ
  | .input _ => 0
  | .named l _ x => slotVisits x l

theorem pin_scans (t : PinCode n) : pinScans t ≤ n+1 := by
  cases t with
  | input => exact Nat.zero_le _
  | named l h x => exact (slot_visits x l).trans (Nat.succ_le_succ h)

def visibleNames (S : Finset (Fin n)) :=
  (List.finRange n).filter fun i => decide (i ∈ S)

theorem visible_mem {S : Finset (Fin n)} {x : Fin n} : x ∈ visibleNames S ↔ x ∈ S := by
  simp [visibleNames]

theorem visible_length (S : Finset (Fin n)) : (visibleNames S).length = S.card := by
  have h : (visibleNames S).toFinset = S := by ext; simp only [List.mem_toFinset,visible_mem]
  have d : (visibleNames S).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup d,h]

def pinAt (S : Finset (Fin n)) (x : Fin n) : PinCode n :=
  .named (visibleNames S) (by rw [visible_length]; simpa using card_le_univ S) x

def rowRead (a : Array Bool) (i : ℕ) : Bool := a[i]?.getD false

def rowImage (spare : Bool) (l : List Bool) := (spare :: l).toArray

theorem slot_read (x : Fin n) (f : Fin n → Bool) (b : Bool) (l : List (Fin n)) :
    rowRead (rowImage b (l.map f)) (slotSearch x l) =
      if x ∈ l then f x else b := by
  simp only [rowRead,rowImage,List.getElem?_toArray]
  induction l with
  | nil => simp [slotSearch]
  | cons y l ih =>
    rw [slotSearch,List.map_cons]
    by_cases h : x = y
    · simp [h]
    simp only [List.mem_cons,h,false_or,ite_false]
    cases e : slotSearch x l with
    | zero => rw [e] at ih; exact ih
    | succ i => rw [e] at ih; exact ih

def rowOf (x₀ : Fin n) (S : Finset (Fin n)) (f : Fin n → Bool) :=
  rowImage (f x₀) ((visibleNames S).map f)

theorem row_read (x₀ : Fin n) (S : Finset (Fin n)) (f : Fin n → Bool) (x : Fin n) :
    rowRead (rowOf x₀ S f) (pinOffset (pinAt S x)) = storeColumn x₀ S f x := by
  simp only [rowOf,pinAt,pinOffset,slot_read,store_column,visible_mem]

/-- In an input instruction the register number is a color. After a
bank instruction it is a finite port number. -/
inductive WirePort (P D : Type) where
  | fixed (b : Bool)
  | get (j : P) (addr : D)

abbrev SourcePin (n : ℕ) (P : Type) := WirePort P (PinCode n)
abbrev OpenRows (P : Type) := P → ℕ → Bool

def portLink : SourcePin n P → WirePort P ℕ
  | .fixed b => .fixed b
  | .get i t => .get i (pinOffset t)

def portRead (v : OpenRows P) : WirePort P ℕ → Bool
  | .fixed b => b
  | .get i x => v i x

def portScan : SourcePin n P → ℕ
  | .fixed _ => 0
  | .get _ i => pinScans i

theorem port_scan (t : SourcePin n P) : portScan t ≤ n+1 := by
  cases t with
  | fixed => exact Nat.zero_le _
  | get _ i => exact pin_scans i

abbrev PinMap (n : ℕ) (P I : Type) := P → Fin n → SourcePin n I

def signals (v : OpenRows I) (f : PinMap n P I) : MarkInput n P :=
  fun j x => portRead v (portLink (f j x))

def externalPins (n : ℕ) (P : Type) : PinMap n P P := fun j x => .get j (.input x)

def externalRows (a : MarkInput n P) : OpenRows P :=
  fun j i => if h : i < n then a j ⟨i,h⟩ else false

theorem external_signals (a : MarkInput n P) :
    signals (externalRows a) (externalPins n P) = a := by
  funext j x
  simp [signals,externalRows,externalPins,portLink,pinOffset,portRead]

end
end SparseFO
