module
public import SparseFO.MachineBounds

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m w : ℕ}
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    [Fintype (L 0)] [Encodable (L 0)]
    (c : SymbolIndex L) (a : Fits L w) (x : Fin m) (D : InputFamily L m)

variable (setup : ℕ → ℕ) (h : LadderBook L) (r : ℕ)

def machineGuarantee (k : ℕ) :=
  let i := machineIndex c a x (sourceBits D) (legal_bits D)
  machineReport c a x D setup k ∧ Published c a x D h r k k ∧
    Published c a x D h r k i

theorem machine_guarantee (mem : Gamma h _ (inputFamily D)) :
    machineGuarantee c a x D setup h r (Cutoff c h a) := by
  have pass := cutoff_valid c h a _ _ mem
  have ok := machine_index c a x D
  exact ⟨machine_report c a x D setup pass,published_file c a x D h r mem le_rfl pass,
    published_file c a x D h r mem (ok.2 _ pass) ok.1⟩

theorem machine_compiler (g : LadderBook L)
    (agree : ∀ i < ReplyLimit c h a r, QueryReplies h i = QueryReplies g i) :
    let k := Cutoff c h a
    let l := Cutoff c g a
    k = l ∧ machinePlans c a setup k = machinePlans c a setup l ∧
    ShallowLimit c h a r k = ShallowLimit c g a r l ∧
    ∀ n (y : Fin n) (R : InputFamily L n), Gamma g _ (inputFamily R) →
      machineGuarantee c a y R setup g r k := by
  obtain ⟨eq,ban⟩ := certificate_replay c h a r g agree
  exact ⟨eq,congrArg (machinePlans c a setup) eq,ban,
    fun _ y R t => eq.symm ▸ machine_guarantee c a y R setup g r t⟩

theorem stable_machines {K : Structures L} (fin : ∀ X R, K X R → Finite X)
    (low : HalfStable K) :
    ∃ (g : LadderBook L) (k : ℕ), CommonDecoder (UniversalSchedule a) k K ∧
      ∀ n (y : Fin n) (R : InputFamily L n), K _ (inputFamily R) →
        ∀ setup r, machineGuarantee c a y R setup g r k := by
  obtain ⟨g,sub⟩ := stable_envelope (half_to_bounds fin low)
  exact ⟨g,Cutoff c g a,common_decoder (cutoff_valid c g a) (fun _ _ t u => sub _ _ u t),
    fun _ y R t s d => machine_guarantee c a y R s g d (sub _ _ ⟨y⟩ t)⟩

end SparseFO
