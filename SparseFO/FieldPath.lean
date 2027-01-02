module
public import SparseFO.TableTransition

@[expose] public section
open Function Finset
namespace SparseFO


variable (e : EnumPlan)

theorem field_path {A : Type} (p : Feed A) (k : A → TrialStack) :
    MillPath e (.field p k) p.ticks (k p.result) := by
  induction p with
  | save | unzip | parity | order => exact event_step (step := trialStep e) _
  | read p q a b =>
    rw [Feed.ticks,add_assoc]
    exact begin_move e (y := .field p fun i => .field (q i) k) rfl ((a _).join (b p.result k))
  | branch b q a => exact begin_move e (y := .field (q b) k) rfl (a b k)
  | @cells I t B v ih =>
    have u := columns_path e v ih (e.visit I) (k ∘ receiveEntries e)
    rw [plan_sum] at u
    exact replace_move e (y := .columns v (e.visit I) (k ∘ receiveEntries e)) rfl u

theorem parser_path {A : Type 1} (p : RecordFeed A) (k : A → TrialStack) :
    MillPath e (.parse p k) p.ticks (k p.value) := by
  induction p with
  | store => exact event_step (step := trialStep e) _
  | low p q b =>
    rw [RecordFeed.ticks,add_assoc]
    exact begin_move e (y := .field p fun i => .parse (q i) k) rfl
      ((field_path e p _).join (b p.result k))
  | take p q a b =>
    rw [RecordFeed.ticks,add_assoc]
    exact begin_move e (y := .parse p fun i => .parse (q i) k) rfl ((a _).join (b p.value k))
  | @family I t B v ih =>
    have u := records_path e v ih (e.visit I) (k ∘ receiveEntries e)
    rw [plan_sum] at u
    exact replace_move e (y := .records v (e.visit I) (k ∘ receiveEntries e)) rfl u

end SparseFO
