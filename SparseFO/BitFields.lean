module
public import SparseFO.BitEngine
public import SparseFO.ZInputStream

@[expose] public section
open Function Finset Encodable
namespace SparseFO

/-- One format bit, one slot per possible tuple. Dense fields use the
leading slot bits. In a list field that bit indicates occupancy, and the
remaining bits are the ordinary binary digits of the tuple in that slot. -/
abbrev FieldBit (m d : ℕ) :=
  Unit ⊕ Fin (m^d) × Option (Fin d × Fin (m.log2+1))

abbrev InputBit (L : ℕ → Type) (m : ℕ) := Σ s : SymbolSet L, FieldBit m s.1

variable {m d : ℕ} {L : ℕ → Type}

def fieldBits : RelationData m d → FieldBit m d → Bool
  | .dense _, .inl _ => true
  | .listed _ _, .inl _ => false
  | .dense f, .inr (i,_) => f i
  | .listed l _, .inr (i,a) =>
    match l[i.val]? with
    | none => false
    | some u => match a with
      | none => true
      | some (j,k) => (u j).val.testBit k

def matchDigit (a : ℕ) (b : Bool) : Circuit ℕ :=
  if b then .atom a else .neg (.atom a)

def allBits {α : Type} (f : α → Circuit ℕ) (l : List α) :=
  Circuit.neg (anyBits (fun i => .neg (f i)) l)

theorem match_digit (t : ℕ → Bool) (a : ℕ) (b : Bool) :
    RunBits t (matchDigit a b) = true ↔ t a = b := by
  cases b <;> simp [matchDigit,RunBits]

theorem all_bits {α : Type} (t : ℕ → Bool) (f : α → Circuit ℕ) (l : List α) :
    RunBits t (allBits f l) = true ↔ ∀ i ∈ l, RunBits t (f i) = true := by
  rw [allBits,RunBits,Bool.not_eq_true',← Bool.not_eq_true,any_bits]
  simp [RunBits]

theorem short_digits (x y : Fin m) :
    (∀ k : Fin (m.log2+1), x.val.testBit k = y.val.testBit k) ↔ x = y := by
  refine ⟨fun h => Fin.ext (Nat.eq_of_testBit_eq fun i => ?_),fun e => by simp [e]⟩
  by_cases b : i < m.log2+1
  · exact h ⟨i,b⟩
  have u := (Nat.lt_log2_self (n := m)).trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp b))
  rw [Nat.testBit_lt_two_pow (x.isLt.trans u),Nat.testBit_lt_two_pow (y.isLt.trans u)]

def slotGate (a : FieldBit m d → ℕ) (v : Fin d → Fin m) (i : Fin (m^d)) :=
  Circuit.both (.atom (a (.inr (i,none)))) (allBits (fun j =>
    allBits (fun k => matchDigit (a (.inr (i,some (j,k)))) ((v j).val.testBit k))
      (List.finRange (m.log2+1))) (List.finRange d))

def fieldGate (a : FieldBit m d → ℕ) (v : Fin d → Fin m) :=
  let flag := a (.inl ())
  eitherBit (.both (.atom flag) (.atom (a (.inr (lexSlots m d v,none)))))
    (.both (.neg (.atom flag)) (anyBits (slotGate a v) (List.finRange (m^d))))

variable (t : ℕ → Bool) (a : FieldBit m d → ℕ) (v : Fin d → Fin m)

theorem slot_gate (l : List (Fin d → Fin m)) (h : l.Nodup)
    (eq : ∀ i, t (a i) = fieldBits (.listed l h) i) (i : Fin (m^d)) :
    RunBits t (slotGate a v i) = true ↔ l[i.val]? = some v := by
  simp only [slotGate,RunBits,Bool.and_eq_true,all_bits,match_digit,eq,List.mem_finRange,
    true_implies,fieldBits]
  cases l[i.val]? with
  | none => simp
  | some u => simp only [true_and,short_digits,Option.some.injEq,funext_iff]

theorem field_gate (D : RelationData m d) (eq : ∀ i, t (a i) = fieldBits D i) :
    RunBits t (fieldGate a v) = true ↔ relationTruth D v := by
  cases D with
  | dense f => simp [fieldGate,either_bit,RunBits,eq,fieldBits,relationTruth]
  | listed l h =>
    simp only [fieldGate,either_bit,Bool.or_eq_true,RunBits,Bool.and_eq_true,eq,fieldBits,
      any_bits,List.mem_finRange,slot_gate t a v l h eq,relationTruth]
    simp only [Bool.false_eq_true,false_and,false_or,Bool.not_false,true_and]
    constructor
    · rintro ⟨i,e⟩; exact List.mem_of_getElem? e
    intro e
    obtain ⟨i,hi,u⟩ := List.mem_iff_getElem.mp e
    have le := h.length_le_card
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at le
    exact ⟨⟨i,hi.trans_le le⟩, (List.getElem?_eq_getElem hi).trans (congrArg some u)⟩

variable [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]

def bitAddress (s : SymbolSet L) (a : FieldBit m s.1) :=
  (fintypeEquivFin (α := InputBit L m) ⟨s,a⟩).val

def bitInput (D : InputFamily L m) (i : ℕ) : Bool :=
  if h : i < Fintype.card (InputBit L m) then
    let j : InputBit L m := fintypeEquivFin.symm ⟨i,h⟩
    fieldBits (D j.1) j.2
  else false

theorem bit_address (D : InputFamily L m) (s : SymbolSet L) (b : FieldBit m s.1) :
    bitInput D (bitAddress s b) = fieldBits (D s) b := by
  unfold bitInput bitAddress
  rw [dite_eq_left (Fin.isLt _)]
  let e : InputBit L m ≃ _ := fintypeEquivFin
  exact congrArg (fun j : InputBit L m => fieldBits (D j.1) j.2) (e.symm_apply_apply ⟨s,b⟩)

end SparseFO
