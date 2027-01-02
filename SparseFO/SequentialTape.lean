module
public import SparseFO.LoopBounds

@[expose] public section
open Function Finset
namespace SparseFO

/-- A true-tuple list has only positive records. A dense table may
also store negative records. Order is arbitrary in the working list. -/
abbrev TapeLine (m : ℕ) := ℕ × List (Fin m) × Bool
abbrev InputTape (m : ℕ) := List (TapeLine m)

variable {m : ℕ}

/-- Unary digits are followed by a terminator. Count both tracks, even
when one of the two reads already determines the comparison. -/
def compareDigits : ℕ → ℕ → Bool × ℕ
  | 0,0 => (true,2)
  | 0,_+1 | _+1,0 => (false,2)
  | x+1,y+1 => let b := compareDigits x y; (b.1,b.2+2)

theorem compare_digits (x y : ℕ) :
    ((compareDigits x y).1 = true ↔ x = y) ∧ (compareDigits x y).2 ≤ 2*(x+1) := by
  induction x generalizing y with
  | zero => cases y <;> simp [compareDigits]
  | succ x ih =>
    cases y with
    | zero => simp [compareDigits]
    | succ y =>
      obtain ⟨e,t⟩ := ih y
      simp only [compareDigits,Nat.succ.injEq,e]
      exact ⟨trivial,by omega⟩

/-- Read the list delimiters, then both fields and combine their bits. -/
def compareFields : List (Fin m) → List (Fin m) → Bool × ℕ
  | [],[] => (true,2)
  | [],_::_ | _::_,[] => (false,2)
  | x::s,y::t =>
    let a := compareDigits x y
    let b := compareFields s t
    (a.1 && b.1,a.2+b.2+3)

theorem compare_fields (s t : List (Fin m)) :
    ((compareFields s t).1 = true ↔ s = t) ∧
    (compareFields s t).2 ≤ (2*m+3)*s.length+2 := by
  induction s generalizing t with
  | nil => cases t <;> simp [compareFields]
  | cons x s ih =>
    cases t with
    | nil => simp [compareFields]
    | cons y t =>
      obtain ⟨a,u⟩ := compare_digits x y
      obtain ⟨b,v⟩ := ih t
      simp only [compareFields,Bool.and_eq_true,a,b,List.cons.injEq,Fin.val_inj,
        List.length_cons,Nat.mul_succ]
      exact ⟨trivial,by omega⟩

def lineSpace (x : TapeLine m) :=
  2*(x.1+1)+(2*m+3)*x.2.1.length+8

def tapeSpace (s : InputTape m) := (s.map lineSpace).sum+1

def tapeRead (r : ℕ) (l : List (Fin m)) : InputTape m → Bool × ℕ
  | [] => (false,1)
  | x::s =>
    let a := compareDigits x.1 r
    let b := compareFields x.2.1 l
    let t := tapeRead r l s
    (a.1 && b.1 && x.2.2 || t.1,a.2+b.2+t.2+6)

theorem tape_read (r : ℕ) (l : List (Fin m)) (s : InputTape m) :
    ((tapeRead r l s).1 = true ↔ (r,l,true) ∈ s) ∧
    (tapeRead r l s).2 ≤ tapeSpace s := by
  induction s with
  | nil => simp [tapeRead,tapeSpace]
  | cons x s ih =>
    obtain ⟨u,v⟩ := ih
    obtain ⟨a,b⟩ := compare_digits x.1 r
    obtain ⟨d,e⟩ := compare_fields x.2.1 l
    constructor
    · rcases x with ⟨q,t,f⟩
      simp only [tapeRead,Bool.or_eq_true,Bool.and_eq_true,a,d,u,List.mem_cons,
        Prod.mk.injEq,and_assoc]
      exact or_congr (and_congr eq_comm (and_congr eq_comm eq_comm)) Iff.rfl
    simp only [tapeRead,tapeSpace,List.map_cons,List.sum_cons,lineSpace] at v ⊢
    omega

def tapeTable (s : InputTape m) (x : Fin m) : FiniteTable (Fin m) where
  point := x
  data := List.finRange m
  complete := List.mem_finRange
  nodup := List.nodup_finRange _
  table r v := (tapeRead r v s).1

end SparseFO
