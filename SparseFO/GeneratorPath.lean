module
public import SparseFO.ForgePath
public import SparseFO.TrialDelivery

@[expose] public section
open Function Finset
namespace SparseFO


variable (e : EnumPlan)

def DeliversTrial (p : MillCase) (t : ℕ) (z : Prog × Prog) :=
  ∃ d, MillPath e (.openCase p) d (.publish z.1 z.2) ∧ t = d+1

theorem delivers_trial (p : MillCase) : DeliversTrial e p p.moves p.pair := by
  cases p with
  | emit x y => exact ⟨_,emit_path e x y,by rw [MillCase.moves]; omega⟩
  | parse g k =>
    let x := (k g.value).1
    let y := (k g.value).2
    have a : MillPath e (stageTrial (.parse g k)) g.ticks (.openCase (.emit x y)) :=
      parser_path e g (fun z => .openCase (.emit (k z).1 (k z).2))
    refine ⟨_,begin_move e (y := stageTrial (.parse g k)) rfl (a.join (emit_path e x y)),?_⟩
    rw [MillCase.moves]
    dsimp only [x,y]
    omega

theorem delivery_steps (p : MillCase) {t : ℕ} {z : Prog × Prog} (h : DeliversTrial e p t z) :
    ∃ n, ReachesOutput (trialDelivery e) (.openCase p) n z ∧ n ≤ t := by
  obtain ⟨d,r,rfl⟩ := h
  exact delivered_path r rfl

theorem delivery_exact (p : MillCase) (t : ℕ) (z : Prog × Prog) :
    DeliversTrial e p t z ↔ t = p.moves ∧ z = p.pair := by
  constructor
  · rintro ⟨d,r,u⟩
    obtain ⟨j,s,v⟩ := delivers_trial e p
    obtain ⟨w,a,b⟩ := path_time r rfl s
    exact ⟨by omega,Prod.ext a b⟩
  rintro ⟨rfl,rfl⟩
  exact delivers_trial e p

end SparseFO
