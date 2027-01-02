module
public import SparseFO.HostCalls

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {P : Type} {K : Structures L} {S : ℕ → SchemeData L}
    {k w : ℕ} [Fintype (PositiveSymbols L)] [∀ n, Countable (L n)]
    [Finite (L 0)] [Finite (Σ n, L n)] {h : LadderBook L}

theorem nested_calls {a : ℕ} (large : 3 ≤ a) (arity : ∀ n, L n → n ≤ a)
    (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)
    (u : ∀ X D, Gamma h X D → PassesAt S D k)
    (m : ∀ X D, PiecesOf K X D → Nonempty X → Gamma h X D)
    (f : RealFO L P Empty) {ε : ℝ} (pos : 0 < ε) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ (Z X : Type) [Finite X] (_e : Z ≃ Option X) (D : StructureOn L Z), PiecesOf K Z D →
      EmittedCalls D f (A*(1+Nat.card X:ℝ)^(2+ε)) (B*(1+Nat.card X:ℝ)^(1+ε)) := by
  have ok := common_decoder u m
  obtain ⟨T,R,J,_,nd,supply⟩ := recursive_supply large arity fin low ok
  obtain ⟨q,reads⟩ := twice_decoded (SharedReader (WithEmpty S) (k+1)) R f
  obtain ⟨d,b⟩ := inner_slack (by norm_num : (1:ℝ) ≤ 2) pos
  obtain ⟨d',_⟩ := inner_slack (by norm_num : (1:ℝ) ≤ 2) d
  let δ := innerSlack 2 ε
  let η := innerSlack 2 δ
  obtain ⟨C,c,size⟩ := scheduled_vertices u m d
  obtain ⟨M,m₀,get⟩ := supply _ d'
  obtain ⟨B,b₀,call⟩ := through_calls nd f q d'
  refine ⟨B*M^(2+η)*(C+1)^(2+δ),B*M^(1+η)*(C+1)^(1+δ),by positivity,by positivity,?_⟩
  intro Z X _ e D mem
  let F := pushModel e D
  have t := push_piece e D mem
  obtain ⟨i,old,_,mid⟩ := (recursive_input large arity fin low ok).2.2.2 X F t
  let H := IndexedHost (WithEmpty S) (prefixReduct F) i
  let p := LocalPoint (WithEmpty S i).desc (prefixReduct F)
  let Y := SchemeVertex (WithEmpty S i) (prefixReduct F)
  let _ : Finite Y := finite_host _ _
  obtain ⟨V,_,G,z,new,j,s,sz⟩ := get _ _ mid
  have a₁ := reads D e H p G z old.2 new
  have r := call Z V D G _ a₁ j s
  rw [add_comm (Nat.card V:ℝ)] at sz
  have y := resize_calls d b₀ m₀ (by rw [le_add_iff_nonneg_right]; positivity) (by positivity) sz r
  have l := size X (prefixReduct F) i (smaller_piece t) old.1
  have v : 1+(Nat.card (Option Y):ℝ) ≤ (C+1)*(1+Nat.card X:ℝ)^(1+δ) := by
    let _ := Fintype.ofFinite Y
    have w : Nat.card (Option Y) = Nat.card Y + 1 := by
      simp only [Nat.card_eq_fintype_card,Fintype.card_option]
    rw [w,Nat.cast_add_one,add_comm (1:ℝ) _,add_mul,one_mul]
    exact add_le_add l (Real.one_le_rpow (by simp) (by positivity))
  apply raise_calls y
  · exact host_substitution (by positivity) (by positivity) d (by norm_num)
      (b 2 (by norm_num) le_rfl) (by simp) (by positivity) v le_rfl
  exact host_substitution (by positivity) (by positivity) d le_rfl
    (b 1 le_rfl (by norm_num)) (by simp) (by positivity) v le_rfl

variable [Encodable (Σ n, L n)] [Encodable (PositiveSymbols L)]

theorem all_arity_windows (a : Fits L w)
    (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)
    (f : RealFO L P Empty) {ε : ℝ} (pos : 0 < ε) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ (Z X : Type) [Finite X] (_e : Z ≃ Option X) (D : StructureOn L Z), PiecesOf K Z D →
      EmittedWindows D f (A*(1+Nat.card X:ℝ)^(2+ε)) (B*(1+Nat.card X:ℝ)^(1+ε)) := by
  have ar : ∀ n, L n → n ≤ max 3 (w+1) := by
    rintro (_|n) r
    · exact Nat.zero_le _
    exact (Nat.succ_le_succ (a n r)).trans (le_max_right _ _)
  have big : 3 ≤ max 3 (w+1) := le_max_left _ _
  obtain ⟨g,sub⟩ := stable_envelope (pieces_stable fin (half_to_bounds fin low))
  obtain ⟨k,ok⟩ := scheduled_description a g
  obtain ⟨A,B,c,d,t⟩ := nested_calls big ar fin low ok (fun _ _ u v => sub _ _ v u) f pos
  exact ⟨A,B,c,d,fun Z X _ e D mem => emitted_windows (t Z X e D mem)⟩

end
end SparseFO
