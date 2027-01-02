module
public import SparseFO.GateEmitter
public import SparseFO.SerialOutput

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m : ℕ}
    {α : Type}

def reqLit : Bool → Request L m
  | true => .truth
  | false => .neg .truth

def reqAny (f : α → Request L m) : List α → Request L m
  | [] => reqLit false
  | h::t => .neg (.both (.neg (f h)) (.neg (reqAny f t)))

def reqAll (f : α → Request L m) (l : List α) :=
  Circuit.neg (reqAny (fun i => .neg (f i)) l)

theorem down_lit (b : Bool) : wireDown (reqLit (L := L) (m := m) b) = bitLiteral b := by
  cases b <;> rfl

theorem down_any (f : α → Request L m) (l : List α) :
    wireDown (reqAny f l) = anyBits (fun i => wireDown (f i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [reqAny,wireDown,anyBits,eitherBit,ih]

theorem down_all (f : α → Request L m) (l : List α) :
    wireDown (reqAll f l) = allBits (fun i => wireDown (f i)) l := by
  simp only [reqAll,wireDown,down_any,allBits]

def reqDigit (b : InputBit L m) (v : Bool) : Request L m :=
  if v then .atom b else .neg (.atom b)

theorem down_digit (b : InputBit L m) (v : Bool) :
    wireDown (reqDigit b v) = matchDigit (wiredPos b.1 b.2) v := by
  cases v <;> rfl

def reqSlot (s : SymbolSet L) (v : Fin s.1 → Fin m) (i : Fin (m^s.1)) : Request L m :=
  .both (.atom ⟨s,.inr (i,none)⟩) (reqAll (fun j =>
    reqAll (fun k => reqDigit ⟨s,.inr (i,some (j,k))⟩ ((v j).val.testBit k))
      (List.finRange (m.log2+1))) (List.finRange s.1))

def reqField (s : SymbolSet L) (v : Fin s.1 → Fin m) : Request L m :=
  let t : Request L m := .atom ⟨s,.inl ()⟩
  let u : Request L m := .atom ⟨s,.inr (lexSlots m s.1 v,none)⟩
  .neg (.both (.neg (.both t u)) (.neg (.both (.neg t)
    (reqAny (reqSlot s v) (List.finRange (m^s.1))))))

theorem down_slot (s : SymbolSet L) (v : Fin s.1 → Fin m) (i : Fin (m^s.1)) :
    wireDown (reqSlot s v i) = slotGate (wiredPos s) v i := by
  simp only [reqSlot,slotGate,wireDown,down_all,down_digit]

theorem down_field (s : SymbolSet L) (v : Fin s.1 → Fin m) :
    wireDown (reqField s v) = fieldGate (wiredPos s) v := by
  simp only [reqField,fieldGate,wireDown,eitherBit,down_any,down_slot]

end SparseFO
