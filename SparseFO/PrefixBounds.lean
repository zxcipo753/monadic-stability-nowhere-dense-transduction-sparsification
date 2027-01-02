module
public import SparseFO.PrefixRestriction

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {P X Y T : Type} {K : Structures L} {Q : ℕ}

theorem smaller_piece {D : StructureOn L (Option X)} (m : PiecesOf K _ D) :
    PiecesOf K X (prefixReduct D) := by
  obtain ⟨Z,F,g,k,b⟩ := m
  exact ⟨Z,F,(⟨some,Option.some_injective X⟩ : X ↪ Option X).trans g,k,
    fun _ _ v => b _ _ (some ∘ v)⟩

theorem size_isolate [Finite Y] {n : ℕ} (e : Fin n ≃ Option Y)
    {C N δ : ℝ} (d : 0 < δ) (a : 1 ≤ N)
    (h : (Nat.card Y:ℝ)+1 ≤ C*N^(1+δ)) :
    (n:ℝ)+1 ≤ (C+1)*N^(1+δ) := by
  let _ := Fintype.ofFinite Y
  have v := Nat.card_congr e
  rw [Nat.card_fin,Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card] at v
  rw [v,Nat.cast_add_one,add_mul,one_mul]
  exact add_le_add h (Real.one_le_rpow a (by positivity))

def AtSmallHost (D : StructureOn L (Option X)) (G : Facts T Unit Empty Y) (p : X → Y)
    (f : RealFO L P Empty) (q : GraphQuestion (SmallTags L T ⊕ P) 0)
    (g : Installed (SmallTags L T ⊕ P) Q) (A B : ℝ) :=
  ∀ {n} (e : Fin n ≃ Option Y),
    let E := indexedEdge e (smallGraph D G p)
    ∃ s : Simple E,
      let code := g n E s
      let H := FreshRun E (3*Radius Q) univ
      let W := orderedVolume s (Radius Q) n H
      (∃ v, AccessTree s (Radius Q) H W v ∧
        (indexedCharge n (v+(writeQuestion q code).writes):ℝ) ≤ A) ∧
      ∀ M,
           let a := indexedMarks e (smallInputs D G p M)
           ((writeQuestion q code).out a Fin.elim0 = true ↔ RealSat D f M Empty.elim) ∧
           (indexedCharge n (answerSteps code a):ℝ) ≤ B

variable [Fintype (PositiveSymbols L)] [Finite (L 0)]
    [∀ n, Countable (L n)] {S : ℕ → SchemeData L} {k : ℕ}
    {h : LadderBook L} (u : ∀ X D, Gamma h X D → PassesAt S D k)
    (m : ∀ X D, PiecesOf K X D → Nonempty X → Gamma h X D)

def SmallExtension (K : Structures L) (S : ℕ → SchemeData L) (k : ℕ)
    (f : RealFO L P Empty) :=
  ∃ (q : GraphQuestion (SmallTags L (outputNames S k) ⊕ P) 0) (Q : ℕ)
      (g : Installed (SmallTags L (outputNames S k) ⊕ P) Q),
    (∀ n E s, FitsRows (g n E s) univ true) ∧
    ∀ ε : ℝ, 0 < ε → ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (X : Type) [Finite X] (D : StructureOn L (Option X)), PiecesOf K _ D →
      ∃ i : Fin (k+2), DecodedAt S k (prefixReduct D) i ∧
        (∀ j, Selected S (prefixReduct D) j → i.val = j) ∧
        AtSmallHost D (IndexedHost (WithEmpty S) (prefixReduct D) i)
          (LocalPoint (WithEmpty S i).desc (prefixReduct D)) f q g
          (A*(1+Nat.card X:ℝ)^(2+ε)) (B*(1+Nat.card X:ℝ)^(1+ε))

include u m in
theorem small_extension (b : ∀ n, L n → n ≤ 2) (f : RealFO L P Empty) :
    SmallExtension K S k f := by
  have all := common_decoder u m
  obtain ⟨q,Q,g,fit,t⟩ := binary_evaluation (SharedReader (WithEmpty S) (k+1)) f b
  refine ⟨q,Q,g,fit,?_⟩
  intro ε pos
  obtain ⟨d,r⟩ := inner_slack (by norm_num : (1:ℝ) ≤ 2) pos
  let δ := innerSlack 2 ε
  obtain ⟨C,c,y⟩ := scheduled_vertices u m d
  obtain ⟨B,bp,a⟩ := t _ all.2.1 _ d
  refine ⟨B*(C+1)^(2+δ),B*(C+1)^(1+δ),by positivity,by positivity,?_⟩
  intro X _ D mem
  obtain ⟨i,z,w,j⟩ := all.2.2.2 _ _ (smaller_piece mem)
  refine ⟨i,z,j,?_⟩
  intro n e
  obtain ⟨l,s⟩ := all.2.2.1 _ _ w
  have v := size_isolate e d (by simp) (y _ _ i (smaller_piece mem) z.1)
  obtain ⟨simple,⟨cost,tree,pre⟩,items⟩ := a _ _ _ z.2 w s e
  refine ⟨simple,⟨cost,tree,host_substitution (by positivity) bp d (by norm_num)
    (r 2 (by norm_num) le_rfl) (by simp) (by positivity) v pre⟩,fun M => ?_⟩
  exact ⟨(items M).1,host_substitution (by positivity) bp d le_rfl
    (r 1 le_rfl (by norm_num)) (by simp) (by positivity) v (items M).2⟩

variable [Encodable (Σ n, L n)] [Encodable (PositiveSymbols L)] {w : ℕ}

theorem stable_binary_extension (a : Fits L w) (b : ∀ n, L n → n ≤ 2)
    (fin : ∀ X D, K X D → Finite X) (low : HalfStable K) :
    ∃ k, CommonDecoder (UniversalSchedule a) k (PiecesOf K) ∧
      ∀ f : RealFO L P Empty, SmallExtension K (UniversalSchedule a) k f := by
  obtain ⟨g,sub⟩ := stable_envelope (pieces_stable fin (half_to_bounds fin low))
  obtain ⟨k,ok⟩ := scheduled_description a g
  exact ⟨k,common_decoder ok (fun _ _ m h => sub _ _ h m),
    fun f => small_extension ok (fun _ _ m h => sub _ _ h m) b f⟩

end
end SparseFO
