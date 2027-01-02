module
public import SparseFO.FieldPath

@[expose] public section
open Function Finset
namespace SparseFO


variable (e : EnumPlan)

theorem digits_path (k : ℕ → TrialStack) (n b : ℕ) :
    MillPath e (.digits n b k) (n+1) (k (b+n)) := by
  induction n generalizing b with
  | zero => exact event_step (step := trialStep e) _
  | succ n ih =>
    rw [show b+(n+1) = b+1+n by omega,show n+1+1 = 1+(n+1) by omega]
    exact begin_move e (y := .digits n (b+1) k) rfl (ih _)

theorem forge_path (p : Forge) (k : Prog → TrialStack) :
    MillPath e (.build p k) p.moves (k p.tree) := by
  induction p generalizing k with
  | lit n =>
    rw [Forge.moves,show n+2 = 1+(n+1) by omega]
    have r := digits_path e (fun x => k (.lit x)) n 0
    rw [Nat.zero_add] at r
    exact begin_move e (y := .digits n 0 (fun x => k (.lit x))) rfl r
  | arg n =>
    rw [Forge.moves,show n+2 = 1+(n+1) by omega]
    have r := digits_path e (fun x => k (.arg x)) n 0
    rw [Nat.zero_add] at r
    exact begin_move e (y := .digits n 0 (fun x => k (.arg x))) rfl r
  | size => exact event_step (step := trialStep e) _
  | op o p q a b =>
    rw [Forge.moves,add_assoc]
    exact begin_move e (y := forgeStep k (.op o p q)) rfl ((a _).join (b _))
  | collect p q a b =>
    rw [Forge.moves,add_assoc]
    exact begin_move e (y := forgeStep k (.collect p q)) rfl ((a _).join (b _))
  | branch t p q a b c =>
    rw [Forge.moves,add_assoc,add_assoc]
    exact begin_move e (y := forgeStep k (.branch t p q)) rfl ((a _).join ((b _).join (c _)))
  | run p q a b =>
    rw [Forge.moves,add_assoc]
    exact begin_move e (y := forgeStep k (.run p q)) rfl ((a _).join (b p.tree k))
  | read p q b =>
    rw [Forge.moves,add_assoc]
    exact begin_move e (y := forgeStep k (.read p q)) rfl ((field_path e p _).join (b p.result k))

theorem emit_path (p q : Forge) :
    MillPath e (.openCase (.emit p q)) (1+(p.moves+q.moves)) (.publish p.tree q.tree) :=
  begin_move e (y := stageTrial (.emit p q)) rfl ((forge_path e p _).join (forge_path e q _))

end SparseFO
