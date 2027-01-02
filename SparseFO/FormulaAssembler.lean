module
public import SparseFO.CodeGeneration

@[expose] public section
open Function Encodable
namespace SparseFO

/-- Instructions use no unbounded immediate operands. A numeral is a
sequence of ticks followed by a separator. Conjunction pops the right
subtree first. Stored subtrees can also be left as a postfix stream. -/
inductive FormOp where
  | tick | push | equal | relation | invert | meet | existsOne | rename
  deriving DecidableEq

structure FormState where
  count : ℕ
  fields : List ℕ
  forms : List FormulaCode

def formStep (s : FormState) : FormOp → FormState
  | .tick => {s with count := s.count+1}
  | .push => ⟨0,s.count::s.fields,s.forms⟩
  | .equal => ⟨0,[],.eq s.count (s.fields.headD 0)::s.forms⟩
  | .relation => ⟨0,[],.rel s.count s.fields::s.forms⟩
  | .invert => {s with forms := .neg (s.forms.headD (.eq 0 0)) :: s.forms.tail}
  | .meet => {s with forms := .both (s.forms.tail.headD (.eq 0 0)) (s.forms.headD (.eq 0 0)) :: s.forms.tail.tail}
  | .existsOne => {s with forms := .ex (s.forms.headD (.eq 0 0)) :: s.forms.tail}
  | .rename => s

def formRun (s : FormState) (p : List FormOp) := p.foldl formStep s

def fieldOps : List ℕ → List FormOp
  | [] => []
  | i::l => fieldOps l ++ List.replicate i .tick ++ [.push]

def equalOps (i j : ℕ) := fieldOps [j] ++ List.replicate i .tick ++ [.equal]
def relationOps (r : ℕ) (l : List ℕ) := fieldOps l ++ List.replicate r .tick ++ [.relation]

def blockOps {J : Type} (f : J → List FormOp) : List J → List FormOp
  | [] => equalOps 0 0
  | j::l => f j ++ blockOps f l ++ [.meet]

def BuildsForm (p : List FormOp) (q : FormulaCode) :=
  ∀ s, formRun ⟨0,[],s⟩ p = ⟨0,[],q::s⟩

theorem form_append (s : FormState) (p q : List FormOp) :
    formRun s (p++q) = formRun (formRun s p) q := List.foldl_append

theorem form_ticks (n j : ℕ) (l : List ℕ) (s : List FormulaCode) :
    formRun ⟨j,l,s⟩ (List.replicate n .tick) = ⟨j+n,l,s⟩ := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change formRun ⟨j+1,l,s⟩ _ = _
    rw [ih,show j+1+n = j+n.succ by omega]

theorem field_ops (l : List ℕ) (s : List FormulaCode) :
    formRun ⟨0,[],s⟩ (fieldOps l) = ⟨0,l,s⟩ := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [fieldOps,form_append,form_append,ih,form_ticks,Nat.zero_add]; rfl

theorem equal_ops (i j : ℕ) : BuildsForm (equalOps i j) (.eq i j) := by
  intro s; rw [equalOps,form_append,form_append,field_ops,form_ticks,Nat.zero_add]; rfl

theorem relation_ops (r : ℕ) (l : List ℕ) : BuildsForm (relationOps r l) (.rel r l) := by
  intro s; rw [relationOps,form_append,form_append,field_ops,form_ticks,Nat.zero_add]; rfl

variable {p q : List FormOp} {b d : FormulaCode}

theorem invert_ops (h : BuildsForm p b) : BuildsForm (p++[.invert]) (.neg b) := by
  intro s; rw [form_append,h]; rfl

theorem meet_ops (h : BuildsForm p b) (g : BuildsForm q d) :
    BuildsForm (p++q++[.meet]) (.both b d) := by
  intro s; rw [form_append,form_append,h,g]; rfl

theorem block_ops {J : Type} {f : J → List FormOp} {g : J → FormulaCode}
    (l : List J) (h : ∀ j, BuildsForm (f j) (g j)) : BuildsForm (blockOps f l) (CodeAll g l) := by
  induction l with
  | nil => exact equal_ops _ _
  | cons j l ih => exact meet_ops (h j) ih

theorem exists_ops (n : ℕ) (h : BuildsForm p b) :
    BuildsForm (p++List.replicate n .existsOne) (QuantifyBlock n b) := by
  induction n with
  | zero => simpa [QuantifyBlock] using h
  | succ n ih =>
    intro s
    rw [List.replicate_succ',← List.append_assoc,form_append,ih,QuantifyBlock]; rfl

end SparseFO
