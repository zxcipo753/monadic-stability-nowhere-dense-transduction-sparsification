module
public import SparseFO.ColumnCost

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q k : ℕ} {P I J : Type}

/-- A builder returns its object and the number of entries written.
Each child builder pays for its own directory entry. -/
structure Built (B : Type) where
  out : B
  writes : ℕ

def writeTable {B : Type} [Fintype I] (f : I → B) : Built (I → B) :=
  ⟨storedArray f, Fintype.card I⟩

def writeFamily {B : Type} [Fintype I] (f : I → Built B) : Built (I → B) :=
  ⟨storedArray fun i => (f i).out, ∑ i, (f i).writes⟩

theorem at_table {B : Type} [Fintype I] (f : I → B) (i : I) :
    (writeTable f).out i = f i := stored_array f i

theorem at_family {B : Type} [Fintype I] (f : I → Built B) (i : I) :
    (writeFamily f).out i = (f i).out := stored_array _ _

/-- Only possible centers need rows. A row has a column for each
original index so it can also answer at the spare position. -/
def writeBall (S : Finset (Fin n)) (near : Fin n → Fin n → Bool) :
    Built (Fin n → Fin n → Bool) :=
  let rows := writeFamily fun y : ↥S =>
    let t := writeTable (near y.val)
    ⟨t.out,1+t.writes⟩
  ⟨fun y => if h : y ∈ S then rows.out ⟨y,h⟩ else fun _ => false, rows.writes⟩

theorem select_table (S : Finset (Fin n)) (a : Fin n → Bool) (near : Fin n → Fin n → Bool) :
    selectColumn S a (writeBall S near).out = selectColumn S a near := by
  simp only [selectColumn]
  split
  next h =>
    have m := (mem_filter.mp (min'_mem _ h)).1
    funext x
    simp only [writeBall,dite_eq_left m,at_family,at_table]
  rfl

theorem ball_writes (S : Finset (Fin n)) (near : Fin n → Fin n → Bool) :
    (writeBall S near).writes = S.card*(1+n) := by
  simp [writeBall,writeFamily,writeTable]

structure FrozenRows (n Q k : ℕ) (J : Type) where
  gone : Fin k → Fin n
  fixed : MarkInput n (Frozen J k Q)

def writePins [Fintype J] (D : BlockData n k) : Built (FrozenRows n Q k J) :=
  let gone := writeTable D.gone
  let rows := writeFamily fun j : Frozen J k Q =>
    let t := writeTable (frozenBits D (fun _ : J => fun _ => false) j)
    ⟨t.out,1+t.writes⟩
  ⟨⟨gone.out,rows.out⟩,1+gone.writes+rows.writes⟩

def pinInput (b : FrozenRows n Q k J) (a : MarkInput n J) : MarkInput n (Frozen J k Q)
  | .old j => a j
  | j => b.fixed j

theorem pins_read [Fintype J] (D : BlockData n k) (a : MarkInput n J) :
    pinInput (writePins (Q := Q) D).out a = frozenBits D a := by
  funext j x
  cases j <;> simp only [pinInput,writePins,at_family,at_table,frozenBits]

theorem pins_writes [Fintype J] (D : BlockData n k) :
    (writePins (J := J) (Q := Q) D).writes =
    1+k+Fintype.card (Frozen J k Q)*(1+n) := by
  simp [writePins,writeTable,writeFamily]

def writeSlots (x₀ : Fin n) (S : Finset (Fin n)) : Built ((Fin n → Bool) → Fin n → Bool) :=
  let names := writeTable fun i : Option ↥S => i.elim x₀ Subtype.val
  let idx := writeTable fun x : Fin n => if h : x ∈ S then some (⟨x,h⟩ : ↥S) else none
  ⟨fun f => let v := storedArray (fun i => f (names.out i))
            fun x => v (idx.out x),1+names.writes+idx.writes⟩

theorem slots_read (x₀ : Fin n) (S : Finset (Fin n)) :
    (writeSlots x₀ S).out = storeColumn x₀ S := by
  funext f x
  simp only [writeSlots,stored_array,at_table,storeColumn]

theorem slots_writes (x₀ : Fin n) (S : Finset (Fin n)) :
    (writeSlots x₀ S).writes = 1+(S.card+1)+n := by
  simp [writeSlots,writeTable]

end
end SparseFO
