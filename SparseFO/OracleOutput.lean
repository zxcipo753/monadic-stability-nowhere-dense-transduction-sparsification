module
public import SparseFO.PlanWords

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {w : ℕ}
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) (a : Fits L w) (r : ℕ)

def HasReplyWord (b : ℕ → ℕ) := ∃ t, (numberSearch c a r b t).isSome = true

def replyStop (b : ℕ → ℕ) (u : HasReplyWord c a r b) := Nat.find u

def oracleOutput (b : ℕ → ℕ) (u : HasReplyWord c a r b) :=
  (numberSearch c a r b (replyStop c a r b u)).get (Nat.find_spec u)

variable (h : LadderBook L)

theorem reply_termination : HasReplyWord c a r (QueryReplies h) := by
  refine ⟨finishBy c a r h,?_⟩
  rw [compiler_halts c a r h le_rfl]; rfl

def readBounds := parsePlans (oracleOutput c a r (QueryReplies h) (reply_termination c a r h))

theorem oracle_output :
    readBounds c a r h = (compiledBounds c a r h,compiledPlans c a (Cutoff c h a)) := by
  exact compiler_sound c a r h (t := replyStop c a r _ (reply_termination c a r h))
    (Option.some_get (Nat.find_spec (reply_termination c a r h))).symm

theorem reply_count :
    let t := replyStop c a r (QueryReplies h) (reply_termination c a r h)
    t ≤ finishBy c a r h ∧
    (∀ i < t, numberSearch c a r (QueryReplies h) i = none) ∧
    ∀ i ≤ t, StageLimit i ≤ StageLimit t := by
  refine ⟨Nat.find_min' (reply_termination c a r h) ?_,fun _ l =>
    Option.not_isSome_iff_eq_none.mp (Nat.find_min (reply_termination c a r h) l),
    fun _ l => stage_mono l⟩
  rw [compiler_halts c a r h le_rfl]; rfl

theorem oracle_compilation :
    let z := readBounds c a r h
    let S := UniversalSchedule a
    let k := z.1.1
    z.2 = compiledPlans c a k ∧
    CommonDecoder S k (Gamma h) ∧
    (∀ X D, Gamma h X D → PassesAt S D k) ∧
    (∀ X D, Gamma h X D → ∀ i ≤ k, PassesAt S D i →
      ¬ CliqueMinor ((BuiltHost (S i).desc D).binary ()) r z.1.2) ∧
    ∀ n (y : Fin n) (R : InputFamily L n), Gamma h _ (inputFamily R) →
      compiledReport c a y R k ∧ Published c a y R h r k k ∧
      Published c a y R h r k (machineIndex c a y (sourceBits R) (legal_bits R)) := by
  rw [oracle_output]
  obtain ⟨v,dec,_,sh⟩ := executable_decoder c h a r
  refine ⟨rfl,dec _ (fun _ _ m _ => m),v,sh,?_⟩
  intro n y R t
  exact ⟨compiled_report c a y R (v _ _ t),(machine_guarantee c a y R (fun _ => 0) h r t).2⟩

theorem stable_programs {K : Structures L} (fin : ∀ X D, K X D → Finite X)
    (low : HalfStable K) :
    ∃ k : ℕ, CommonDecoder (UniversalSchedule a) k K ∧
      ∀ n (y : Fin n) (R : InputFamily L n), K _ (inputFamily R) →
        compiledReport c a y R k := by
  obtain ⟨g,sub⟩ := stable_envelope (half_to_bounds fin low)
  exact ⟨Cutoff c g a,common_decoder (cutoff_valid c g a) (fun _ _ t u => sub _ _ u t),
    fun _ y R t => compiled_report c a y R (cutoff_valid c g a _ _ (sub _ _ ⟨y⟩ t))⟩

end SparseFO
