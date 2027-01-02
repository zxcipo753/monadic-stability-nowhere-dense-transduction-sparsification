module
public import SparseFO.HostSlack

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {P : Type} {K : Structures L} [Fintype (PositiveSymbols L)]
    [Finite (L 0)] [∀ n, Countable (L n)] {S : ℕ → SchemeData L} {k : ℕ}
    {h : LadderBook L} (u : ∀ X D, Gamma h X D → PassesAt S D k)
    (m : ∀ X D, K X D → Nonempty X → Gamma h X D)

abbrev outputNames (S : ℕ → SchemeData L) (k : ℕ) :=
  IndexPalette (fun i : Fin (k+2) => SchemeColors (WithEmpty S i))

def DecodedAnswerBound (K : Structures L) (S : ℕ → SchemeData L) (k : ℕ) (p : RealFO L P Empty)
    (ε : ℝ) :=
  ∃ (q : GraphQuestion (outputNames S k ⊕ P) 0) (Q : ℕ) (A B : ℝ), 0 ≤ A ∧ 0 ≤ B ∧
    ∀ (X : Type) [Finite X] (D : StructureOn L X), K X D →
      ∃ i : Fin (k+2), DecodedAt S k D i ∧ (∀ j, Selected S D j → i.val = j) ∧
        ∀ {n : ℕ} (e : Fin n ≃ SchemeVertex (WithEmpty S i) D),
          hasTables p q Q D (IndexedHost (WithEmpty S) D i)
            (LocalPoint (WithEmpty S i).desc D) e
            (A*(1+Nat.card X:ℝ)^(2+ε)) (B*(1+Nat.card X:ℝ)^(1+ε))

include u m in
theorem selected_answers (p : RealFO L P Empty) {ε : ℝ} (pos : 0 < ε) :
    DecodedAnswerBound K S k p ε := by
  obtain ⟨d,b⟩ := inner_slack (by norm_num : (1:ℝ) ≤ 2) pos
  let δ := innerSlack 2 ε
  have all := common_decoder u m
  obtain ⟨C,c,g⟩ := scheduled_vertices u m d
  obtain ⟨q,Q,B,r,t⟩ := host_plan all.2.1 (SharedReader (WithEmpty S) (k+1)) p d
  refine ⟨q,Q,B*C^(2+δ),B*C^(1+δ),by positivity,by positivity,?_⟩
  intro X _ D mem
  obtain ⟨i,a,z,j⟩ := all.2.2.2 X D mem
  refine ⟨i,a,j,?_⟩
  intro n e
  have y := g X D i mem a.1
  rw [← Nat.card_congr e,Nat.card_fin] at y
  have plan := t _ _ _ a.2 z (all.2.2.1 _ _ z).2 e
  exact tables_mono plan
    (host_substitution c r d (by norm_num) (b 2 (by norm_num) le_rfl)
      (by simp) (by positivity) y le_rfl)
    (host_substitution c r d le_rfl (b 1 le_rfl (by norm_num))
      (by simp) (by positivity) y le_rfl)

variable [Encodable (Σ n, L n)] [Encodable (PositiveSymbols L)] {w : ℕ}

theorem stable_answers (a : Fits L w) (fin : ∀ X D, K X D → Finite X)
    (low : HalfStable K) :
    ∃ k, CommonDecoder (UniversalSchedule a) k K ∧
      ∀ (p : RealFO L P Empty) {ε : ℝ}, 0 < ε → DecodedAnswerBound K (UniversalSchedule a) k p ε := by
  obtain ⟨g,sub⟩ := stable_envelope (half_to_bounds fin low)
  obtain ⟨k,ok⟩ := scheduled_description a g
  exact ⟨k,common_decoder ok (fun _ _ m n => sub _ _ n m),
    fun p _ t => selected_answers ok (fun _ _ m n => sub _ _ n m) p t⟩

end
end SparseFO
