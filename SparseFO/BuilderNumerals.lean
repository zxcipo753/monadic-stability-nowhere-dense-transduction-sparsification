module
public import SparseFO.BuilderSections

@[expose] public section
open Function Finset
namespace SparseFO
variable {M : IndexMachine} {pc i k : ℕ} {y : Prog × Prog}

variable {s t u : List Prog} {w v : List BuildOp}

theorem block_append (a : BlockWrites w s t) (b : BlockWrites v t u) :
    BlockWrites (w++v) s u := by
  intro M pc i k y h z
  rw [List.length_append,← add_assoc] at z
  rw [List.length_append,add_assoc]
  exact a (section_left h) (b (section_right h) z)

theorem write_single (op : BuildOp)
    (step : ∀ (M : IndexMachine) (pc i : ℕ), M.code[pc]? = some op →
        buildStep M (atBuild pc i 0 s) = .inr (atBuild (pc+1) i 0 t)) :
    BlockWrites [op] s t := by
  intro M pc i k y h z
  rw [List.length_singleton,Nat.one_add]
  exact .next (step M pc i (section_head h)) z

def numeralBlock (a : ℕ) (op : BuildOp) := increments a ++ op :: decrements a

theorem write_numeral (a : ℕ) (op : BuildOp) (z : Prog) (s : List Prog)
    (step : ∀ (M : IndexMachine) (pc i : ℕ), M.code[pc]? = some op →
        buildStep M (atBuild pc i a s) = .inr (atBuild (pc+1) i a (z::s))) :
    BlockWrites (numeralBlock a op) s (z::s) := by
  intro M pc i k y h v
  rw [numeralBlock] at h
  have j := section_right h
  rw [numeralBlock,List.length_append,List.length_cons] at v ⊢
  rw [add_assoc,Nat.succ_add]
  apply push_number a 0 s (section_left h)
  rw [Nat.zero_add]
  refine .next (step M _ i (section_head j)) (drop_number a _ (section_tail j) ?_)
  rw [show pc+(increments a).length+1+(decrements a).length =
    pc+((increments a).length+((decrements a).length+1)) by omega]
  exact v

end SparseFO
