module
public import SparseFO.TapeCertificate

@[expose] public section
open Function Finset
namespace SparseFO

/-- Least significant digit first. The zero field has one digit. -/
def shortField (v : ℕ) : List Bool := if v = 0 then [false] else v.bits

/-- Unwinding the read stack doubles a unary counter and appends one bit.
Charge a read, a stack operation and two sweeps of both copies. -/
def unpackField : List Bool → ℕ × ℕ
  | [] => (0,1)
  | b::s => let t := unpackField s; (Nat.bit b t.1,t.2 + 4*(t.1+1)+2)

theorem unpack_bits (v : ℕ) : (unpackField v.bits).1 = v ∧
    (unpackField v.bits).2 ≤ 1+10*v := by
  induction v using Nat.binaryRec' with
  | zero => exact ⟨rfl,le_rfl⟩
  | bit b n nz ih =>
    rw [Nat.bits_append_bit n b nz,unpackField]
    simp only [ih.1,Nat.bit_val,true_and]
    cases b <;> simp at nz ⊢ <;> omega

theorem unpack_field (v : ℕ) : (unpackField (shortField v)).1 = v ∧
    (unpackField (shortField v)).2 ≤ 7+10*v := by
  unfold shortField
  split
  · subst v; exact ⟨rfl,le_rfl⟩
  exact ⟨(unpack_bits v).1,(unpack_bits v).2.trans (by omega)⟩

variable {d m : ℕ}

/-- The first coordinate varies slowest. -/
def lexSlots (m d : ℕ) : (Fin d → Fin m) ≃ Fin (m^d) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv

theorem lex_digit (i : Fin (m^d)) (j : Fin d) :
    ((lexSlots m d).symm i j).val = (i.val / m^j.rev.val) % m := rfl

/-- Each symbol can independently select the input convention. -/
inductive RawRelation (m d : ℕ) where
  | dense : (Fin (m^d) → Bool) → RawRelation m d
  | listed : List (Fin d → List Bool) → RawRelation m d

inductive RelationData (m d : ℕ) where
  | dense : (Fin (m^d) → Bool) → RelationData m d
  | listed (l : List (Fin d → Fin m)) : l.Nodup → RelationData m d

def rawRelation : RelationData m d → RawRelation m d
  | .dense f => .dense f
  | .listed l _ => .listed (l.map fun v j => shortField (v j))

def fieldValue (x : Fin m) (b : List Bool) : Fin m :=
  let i := (unpackField b).1
  if h : i < m then ⟨i,h⟩ else x

def readRelation (x : Fin m) : RawRelation m d → List ((Fin d → Fin m) × Bool)
  | .dense f => List.ofFn fun i => ((lexSlots m d).symm i,f i)
  | .listed l => l.map fun v => (fun j => fieldValue x (v j),true)

def relationRows : RelationData m d → List ((Fin d → Fin m) × Bool)
  | .dense f => List.ofFn fun i => ((lexSlots m d).symm i,f i)
  | .listed l _ => l.map fun v => (v,true)

theorem read_relation (x : Fin m) (a : RelationData m d) :
    readRelation x (rawRelation a) = relationRows a := by
  cases a with
  | dense => rfl
  | listed l h =>
    have f (y : Fin m) : fieldValue x (shortField y) = y := by
      simp [fieldValue,(unpack_field y).1]
    simp [readRelation,rawRelation,relationRows,List.map_map,Function.comp_def,f]

theorem distinct_rows (a : RelationData m d) :
    ((relationRows a).map Prod.fst).Nodup := by
  cases a with
  | dense f => rw [relationRows,List.map_ofFn,List.nodup_ofFn]; exact (lexSlots m d).symm.injective
  | listed l h => simpa [relationRows,List.map_map,Function.comp_def] using h

def relationTruth (a : RelationData m d) (v : Fin d → Fin m) : Prop :=
  match a with
  | .dense f => f (lexSlots m d v) = true
  | .listed l _ => v ∈ l

theorem relation_truth (a : RelationData m d) (v : Fin d → Fin m) :
    (v,true) ∈ relationRows a ↔ relationTruth a v := by
  cases a with
  | listed => simp [relationRows,relationTruth]
  | dense f =>
    simp only [relationRows,relationTruth,List.mem_ofFn,Prod.mk.injEq]
    constructor
    · rintro ⟨i,rfl,h⟩; simpa using h
    exact fun h => ⟨_,(lexSlots m d).symm_apply_apply v,h⟩

end SparseFO
