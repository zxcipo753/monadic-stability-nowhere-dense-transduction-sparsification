module
public import SparseFO.GraphProgram

@[expose] public section
open Function Finset
namespace SparseFO


variable {P : Type} {m n k : ℕ} (g : BitStore) (f : P ≃ Fin m) (p : GraphQuestion P k)

abbrev SheetChoices := ∀ d, BinderFiles (specializeJob p d).exec.val.1

theorem sheet_choices : Nonempty (SheetChoices p) :=
  ⟨fun d => (binderFiles (specializeJob p d).exec.val.1).out⟩

inductive GraphChain (n : ℕ) (P : Type) : Type 1 where
  | measure (p : Press n ℕ)
  | construct (p : Press n (Assembly n P))
  | write (s : WriteState n)

variable (o : SheetChoices p)

def chainStep : GraphChain n P → ObjectTape n ⊕ GraphChain n P
  | .measure (.issue op t) => .inr (.measure (t op.read))
  | .measure (.endJob d) =>
    let r := (specializeJob p d).exec.val
    .inr (.construct (openSheet n g p d r (o d)).action)
  | .construct (.issue op t) => .inr (.construct (t op.read))
  | .construct (.endJob y) => .inr (.write ([.visit (fun j => (f j).val) y],[]))
  | .write s => (assembleStep s).map id GraphChain.write

theorem carry_writer {s : WriteState n} {i : ℕ} {t : ObjectTape n}
    (r : ReachesOutput assembleStep s i t) :
    ReachesOutput (chainStep g f p o) (.write s) i t := by
  induction r with
  | last h => exact .last (by rw [chainStep,h]; rfl)
  | @next _ u _ _ h _ ih => exact .next (u := .write u) (by rw [chainStep,h]; rfl) ih

theorem command_positive {X : Type} (a : PressOp n X) : 0 < a.price := by
  cases a <;> simp [PressOp.price]

theorem carry_construct (v : Press n (Assembly n P)) :
    ∃ t, ReachesOutput (chainStep g f p o) (.construct v) t
      (stackAssembly v.out (fun j => (f j).val)) ∧ t ≤ v.cost + (assemblyMoves v.out+1) + 1 := by
  induction v with
  | endJob y =>
    refine ⟨_,.next rfl (carry_writer g f p o (stack_ticks y (fun j => (f j).val)).1),?_⟩
    simp [Press.cost,Press.out]
  | issue op t ih =>
    obtain ⟨u,r,h⟩ := ih op.read
    refine ⟨u+1,.next rfl r,?_⟩
    rw [Press.cost,Press.out]
    have := command_positive op
    omega

theorem carry_measure (v : Press n ℕ) :
    let r := (specializeJob p v.out).exec.val
    let j := (openSheet n g p v.out r (o v.out)).action
    ∃ t, ReachesOutput (chainStep g f p o) (.measure v) t
      (stackAssembly j.out (fun i => (f i).val)) ∧ t ≤ v.cost+j.cost+(assemblyMoves j.out+1)+2 := by
  induction v with
  | endJob y =>
    intro r j
    obtain ⟨u,l,h⟩ := carry_construct g f p o j
    refine ⟨u+1,.next rfl l,?_⟩
    rw [Press.cost]; omega
  | issue op t ih =>
    obtain ⟨u,r,h⟩ := ih op.read
    refine ⟨u+1,.next rfl r,?_⟩
    rw [Press.cost,Press.out]
    have := command_positive op
    omega

end SparseFO
