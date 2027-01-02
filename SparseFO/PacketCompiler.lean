module
public import SparseFO.PacketCosts

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {w : ℕ}
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    [Fintype (L 0)] [Encodable (L 0)]
    (c : SymbolIndex L) (a : Fits L w) (h : LadderBook L) (r : ℕ)

def packetGuarantee (k : ℕ) {m : ℕ} (x : Fin m) (D : InputFamily L m) :=
  packetReport c a x D k ∧ Published c a x D h r k k ∧
    Published c a x D h r k (rawIndex c a x (sourceBits D) (legal_bits D))

theorem packet_guarantee {m : ℕ} (x : Fin m) (D : InputFamily L m)
    (mem : Gamma h _ (inputFamily D)) :
    packetGuarantee c a h r (Cutoff c h a) x D := by
  have g := published_pages c a x D h r mem
  refine ⟨packet_report c a x D (cutoff_valid c h a _ _ mem),g.2.1,?_⟩
  rw [raw_index]
  exact g.2.2

theorem packet_compiler (g : LadderBook L)
    (agree : ∀ i < ReplyLimit c h a r, QueryReplies h i = QueryReplies g i) :
    let k := Cutoff c h a
    let l := Cutoff c g a
    k = l ∧ packetPlans c a k = packetPlans c a l ∧
    ShallowLimit c h a r k = ShallowLimit c g a r l ∧
    ∀ n (y : Fin n) (D : InputFamily L n), Gamma g _ (inputFamily D) →
      packetGuarantee c a g r k y D := by
  obtain ⟨eq,_,ban,_⟩ := compiled_pages c a h r g agree
  exact ⟨eq,congrArg (packetPlans c a) eq,ban,
    fun _ y D t => eq.symm ▸ packet_guarantee c a g r y D t⟩

theorem stable_packets {K : Structures L} (fin : ∀ X D, K X D → Finite X) (low : HalfStable K) :
    ∃ (g : LadderBook L) (k : ℕ), CommonDecoder (UniversalSchedule a) k K ∧
      ∀ n (y : Fin n) (D : InputFamily L n), K _ (inputFamily D) →
        ∀ d, packetGuarantee c a g d k y D := by
  obtain ⟨g,sub⟩ := stable_envelope (half_to_bounds fin low)
  exact ⟨g,Cutoff c g a,common_decoder (cutoff_valid c g a) (fun _ _ t u => sub _ _ u t),
    fun _ y D t d => packet_guarantee c a g d y D (sub _ _ ⟨y⟩ t)⟩

end SparseFO
