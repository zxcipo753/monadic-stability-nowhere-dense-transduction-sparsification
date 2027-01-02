module
public import SparseFO.IndexMachine

@[expose] public section
open Function Finset
namespace SparseFO
variable {M : IndexMachine} {pc i k : ℕ} {y : Prog × Prog}

def SectionAt (M : IndexMachine) (pc : ℕ) (w : List BuildOp) :=
  ∀ j op, w[j]? = some op → M.code[pc+j]? = some op

variable {op : BuildOp} {w u : List BuildOp}

theorem section_head (h : SectionAt M pc (op::w)) : M.code[pc]? = some op := h 0 _ rfl

theorem section_tail (h : SectionAt M pc (op::w)) : SectionAt M (pc+1) w := by
  intro j a e
  rw [add_assoc,add_comm 1]
  exact h (j+1) a e

theorem section_left (h : SectionAt M pc (w++u)) : SectionAt M pc w := by
  intro j a e
  apply h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose]
  exact e

theorem section_right (h : SectionAt M pc (w++u)) : SectionAt M (pc+w.length) u := by
  intro j a e
  rw [add_assoc]
  apply h
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  exact e

def atBuild (pc i a : ℕ) (s : List Prog) : BuildState := ⟨pc,#[i,a],s⟩

def BlockWrites (w : List BuildOp) (s t : List Prog) :=
  ∀ {M pc i k y}, SectionAt M pc w →
    ReachesOutput (buildStep M) (atBuild (pc+w.length) i 0 t) k y →
    ReachesOutput (buildStep M) (atBuild pc i 0 s) (w.length+k) y

def increments : ℕ → List BuildOp
  | 0 => []
  | a+1 => .add 1 :: increments a

def decrements : ℕ → List BuildOp
  | 0 => []
  | a+1 => .take 1 0 :: decrements a

theorem push_number (a z : ℕ) (s : List Prog)
    (h : SectionAt M pc (increments a))
    (v : ReachesOutput (buildStep M) (atBuild (pc+(increments a).length) i (z+a) s) k y) :
    ReachesOutput (buildStep M) (atBuild pc i z s) ((increments a).length+k) y := by
  induction a generalizing pc z with
  | zero => simpa [increments] using v
  | succ a ih =>
    rw [increments] at h
    rw [increments,List.length_cons] at v ⊢
    rw [Nat.succ_add]
    refine .next (u := atBuild (pc+1) i (z+1) s) ?_ (ih (z+1) (section_tail h) ?_)
    · simp [buildStep,atBuild,section_head h]
    rw [show pc+1+(increments a).length = pc+((increments a).length+1) by omega,
      show z+1+a=z+(a+1) by omega]
    exact v

theorem drop_number (a : ℕ) (s : List Prog)
    (h : SectionAt M pc (decrements a))
    (v : ReachesOutput (buildStep M) (atBuild (pc+(decrements a).length) i 0 s) k y) :
    ReachesOutput (buildStep M) (atBuild pc i a s) ((decrements a).length+k) y := by
  induction a generalizing pc with
  | zero => simpa [decrements] using v
  | succ a ih =>
    rw [decrements] at h
    rw [decrements,List.length_cons] at v ⊢
    rw [Nat.succ_add]
    refine .next (u := atBuild (pc+1) i a s) ?_ (ih (section_tail h) ?_)
    · simp [buildStep,atBuild,section_head h]
    rw [show pc+1+(decrements a).length = pc+((decrements a).length+1) by omega]
    exact v

end SparseFO
