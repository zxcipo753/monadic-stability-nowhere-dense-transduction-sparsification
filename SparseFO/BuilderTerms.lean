module
public import SparseFO.BuilderNumerals

@[expose] public section
open Function Finset
namespace SparseFO
variable {M : IndexMachine} {pc i k : ℕ} {y : Prog × Prog}

def termBlock : Prog → List BuildOp
  | .lit a => numeralBlock a (.literal 1)
  | .arg a => numeralBlock a (.argument 1)
  | .size => [.size]
  | .op b p q => termBlock p ++ termBlock q ++ [.binary b]
  | .collect p q => termBlock p ++ termBlock q ++ [.collect]
  | .branch p q z => termBlock p ++ termBlock q ++ termBlock z ++ [.branch]

theorem write_term (p : Prog) (s : List Prog) : BlockWrites (termBlock p) s (p::s) := by
  induction p generalizing s with
  | lit a =>
    apply write_numeral a (.literal 1) (.lit a)
    intro M j u h
    simp [buildStep,atBuild,h]
  | arg a =>
    apply write_numeral a (.argument 1) (.arg a)
    intro M j u h
    simp [buildStep,atBuild,h]
  | size =>
    apply write_single .size
    intro M j u h
    simp [buildStep,atBuild,h]
  | op b p q ih jh =>
    refine block_append (block_append (ih s) (jh _)) (write_single (.binary b) ?_)
    intro M j u h
    simp [buildStep,atBuild,h]
  | collect p q ih jh =>
    refine block_append (block_append (ih s) (jh _)) (write_single .collect ?_)
    intro M j u h
    simp [buildStep,atBuild,h]
  | branch p q z ih jh th =>
    refine block_append (block_append (block_append (ih s) (jh _)) (th _)) (write_single .branch ?_)
    intro M j u h
    simp [buildStep,atBuild,h]

def pairBlock (p : Prog × Prog) := (termBlock p.1 ++ termBlock p.2) ++ [.send]

theorem write_pair (p : Prog × Prog) (i : ℕ) (h : SectionAt M pc (pairBlock p)) :
    ReachesOutput (buildStep M) (atBuild pc i 0 []) (pairBlock p).length p := by
  rw [pairBlock] at h ⊢
  rw [List.length_append]
  refine block_append (write_term p.1 []) (write_term p.2 _) (section_left h) (.last ?_)
  simp only [buildStep,atBuild,section_head (section_right h)]

end SparseFO
