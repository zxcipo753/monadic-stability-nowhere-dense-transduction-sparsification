module
public import SparseFO.Circuit

@[expose] public section
namespace SparseFO

/-- Read-only bit tape with a left end, a stack of single bits, and a
write-only output stack. The head can move by just one square per step. -/
inductive Pulse where
  | right | left | copy | one | flip | meet | emit
  deriving DecidableEq

structure BitState where
  head : ℕ
  stack : List Bool
  out : List Bool

def pulseStep (t : ℕ → Bool) (s : BitState) : Pulse → BitState
  | .right => { s with head := s.head + 1 }
  | .left => { s with head := s.head - 1 }
  | .copy => { s with stack := t s.head :: s.stack }
  | .one => { s with stack := true :: s.stack }
  | .flip => { s with stack := (!(s.stack.headD false)) :: s.stack.tail }
  | .meet => { s with stack := (s.stack.tail.headD false && s.stack.headD false) :: s.stack.tail.tail }
  | .emit => { s with stack := s.stack.tail, out := s.stack.headD false :: s.out }

def pulseRun (t : ℕ → Bool) (s : BitState) (p : List Pulse) := p.foldl (pulseStep t) s

def walkCode (i : ℕ) : List Pulse :=
  List.replicate i .right ++ [.copy] ++ List.replicate i .left

def bitCode : Circuit ℕ → List Pulse
  | .truth => [.one]
  | .atom i => walkCode i
  | .neg p => bitCode p ++ [.flip]
  | .both p q => bitCode p ++ bitCode q ++ [.meet]

variable (t : ℕ → Bool) (u v : List Bool)

theorem pulse_append (s : BitState) (p q : List Pulse) :
    pulseRun t s (p ++ q) = pulseRun t (pulseRun t s p) q := List.foldl_append

theorem walk_right (i h : ℕ) :
    pulseRun t ⟨h,u,v⟩ (List.replicate i .right) = ⟨h+i,u,v⟩ := by
  induction i generalizing h with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ]
    change pulseRun t ⟨h+1,u,v⟩ _ = _
    rw [ih,show h+1+i = h+i.succ by omega]

theorem walk_left (i : ℕ) :
    pulseRun t ⟨i,u,v⟩ (List.replicate i .left) = ⟨0,u,v⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ]
    exact ih

theorem bit_code (p : Circuit ℕ) :
    pulseRun t ⟨0,u,v⟩ (bitCode p) = ⟨0,RunBits t p :: u,v⟩ := by
  induction p generalizing u with
  | truth => rfl
  | atom i =>
    rw [bitCode,walkCode,pulse_append,pulse_append,walk_right,Nat.zero_add]
    exact walk_left t _ _ i
  | neg p ih =>
    rw [bitCode,pulse_append,ih]; rfl
  | both p q ih jh =>
    rw [bitCode,pulse_append,pulse_append,ih,jh]; rfl

def printBits {α : Type} (f : α → Circuit ℕ) (l : List α) :=
  l.flatMap fun i => bitCode (f i) ++ [.emit]

theorem print_bits {α : Type} (f : α → Circuit ℕ) (l : List α) :
    pulseRun t ⟨0,u,v⟩ (printBits f l) = ⟨0,u,(l.map (RunBits t ∘ f)).reverse ++ v⟩ := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    rw [printBits,List.flatMap_cons,pulse_append,pulse_append,bit_code]
    rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih _

theorem print_length {α : Type} (f : α → Circuit ℕ) (l : List α) {b : ℕ}
    (lim : ∀ i, (bitCode (f i)).length ≤ b) : (printBits f l).length ≤ l.length*(b+1) := by
  induction l with
  | nil => simp [printBits]
  | cons i l ih =>
    simp only [printBits,List.flatMap_cons,List.length_append,List.length_nil,
      List.length_cons,Nat.succ_mul] at ih ⊢
    have := lim i
    omega

def bitLiteral : Bool → Circuit ℕ
  | true => .truth
  | false => .neg .truth

def eitherBit (p q : Circuit ℕ) := Circuit.neg (.both (.neg p) (.neg q))

def anyBits {α : Type} (f : α → Circuit ℕ) : List α → Circuit ℕ
  | [] => bitLiteral false
  | i::l => eitherBit (f i) (anyBits f l)

theorem bit_literal (b : Bool) : RunBits t (bitLiteral b) = b ∧ (bitCode (bitLiteral b)).length ≤ 2 := by
  cases b <;> exact ⟨rfl,by decide⟩

theorem either_bit (p q : Circuit ℕ) :
    RunBits t (eitherBit p q) = (RunBits t p || RunBits t q) := by
  simp only [eitherBit,RunBits]
  cases RunBits t p <;> cases RunBits t q <;> rfl

theorem any_bits {α : Type} (f : α → Circuit ℕ) (l : List α) :
    RunBits t (anyBits f l) = true ↔ ∃ i ∈ l, RunBits t (f i) = true := by
  induction l with
  | nil => simp [anyBits,(bit_literal t _).1]
  | cons i l ih => simp [anyBits,either_bit,ih]

theorem any_length {α : Type} (f : α → Circuit ℕ) (l : List α) {b : ℕ}
    (lim : ∀ i, (bitCode (f i)).length ≤ b) :
    (bitCode (anyBits f l)).length ≤ l.length*(b+5)+2 := by
  induction l with
  | nil => exact le_of_eq (by simp [anyBits,bitLiteral,bitCode])
  | cons i l ih =>
    simp only [anyBits,eitherBit,bitCode,List.length_append,List.length_nil,
      List.length_cons,Nat.succ_mul]
    have := lim i
    omega

end SparseFO
