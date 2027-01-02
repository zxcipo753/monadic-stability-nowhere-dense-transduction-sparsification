module
public import SparseFO.PrefixShelf

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} {T U : Type} {w m b : ℕ}
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    [Encodable (Σ n, L n)] [ReadableKey (Σ n, L n)] [Fintype (L 0)] [Encodable (L 0)]
    (R : GraphReader L T) (S : GraphReader (StepSymbol L T) U)
    (a : Fits L w) (f : U ⊕ Empty ≃ Fin b)


def ShelfCascade (c : SymbolIndex L) (s : InputTape m) (x : Fin m)
    {X : Type} (e : Fin m ≃ Option X) (i : ℕ) (A B : ℝ) :=
  let D := tapeModel c s x
  ∃ (Y W : Type) (_ : Finite Y) (_ : Finite W)
    (H : Facts T Unit Empty Y) (p : X → Y) (G : Facts U Unit Empty W) (y : Option Y → W),
    CorrectGraph H R (prefixReduct (pushModel e D)) p ∧
    CorrectGraph G S (stepModel (pushModel e D) H p) y ∧
    PrefixShelf R S a f c s x i e G p y A B

variable {K : Structures L} {k : ℕ} [∀ n, Countable (L n)] [Finite (Σ n, L n)]

theorem shelf_cascade {d : ℕ} (large : 3 ≤ d) (arity : ∀ n, L n → n ≤ d)
    (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)
    {h : LadderBook L} (u : ∀ X D, Gamma h X D → PassesAt (UniversalSchedule a) D k)
    (sub : ∀ X D, PiecesOf K X D → Nonempty X → Gamma h X D) :
    let A := UniversalSchedule a
    ∃ (U : Type) (S : GraphReader (StepSymbol L (outputNames A k)) U)
      (m : ℕ) (f : U ⊕ Empty ≃ Fin m), ∀ ε : ℝ, 0 < ε →
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ (m : ℕ) (X : Type) [Finite X] (c : SymbolIndex L)
      (s : InputTape m) (x : Fin m), PiecesOf K _ (tapeModel c s x) →
      ∀ (e : Fin m ≃ Option X) (i : ℕ), FirstPass A (tapeModel c s x) i →
      ShelfCascade (SharedReader (WithEmpty A) (k+1)) S a f c s x e i
        (C*(1+Nat.card X:ℝ)^(2+ε)) (B*(1+Nat.card X:ℝ)^(1+ε)) := by
  intro A
  have ok := common_decoder u sub
  obtain ⟨U,S,J,fU,nd,supply⟩ := recursive_supply large arity fin low ok
  let f := Finite.equivFin (U ⊕ Empty)
  let R := SharedReader (WithEmpty A) (k+1)
  refine ⟨U,S,_,f,?_⟩
  intro ε pos
  obtain ⟨r,b⟩ := inner_slack (by norm_num : (1:ℝ) ≤ 2) pos
  obtain ⟨l,b'⟩ := inner_slack (by norm_num : (1:ℝ) ≤ 2) r
  let δ := innerSlack 2 ε
  let η := innerSlack 2 δ
  obtain ⟨C,c,size⟩ := scheduled_vertices u sub r
  obtain ⟨M,m₀,get⟩ := supply _ l
  obtain ⟨B,b₀,call⟩ := prefix_shelf R S a f nd l k
  refine ⟨B*M^(2+η)*(C+1)^(2+δ),B*M^(1+η)*(C+1)^(1+δ),by positivity,by positivity,?_⟩
  intro m X _ c₀ s₀ x mem e i first
  let D := tapeModel c₀ s₀ x
  let F := pushModel e D
  have t := push_piece e D mem
  obtain ⟨j,old,_,mid⟩ := (recursive_input large arity fin low ok).2.2.2 X F t
  let H := IndexedHost (WithEmpty A) (prefixReduct F) j
  let p := LocalPoint (WithEmpty A j).desc (prefixReduct F)
  let Y := SchemeVertex (WithEmpty A j) (prefixReduct F)
  let _ : Finite Y := finite_host _ _
  obtain ⟨V,_,G,z,new,g,s,sz⟩ := get _ _ mid
  have ik := first.2 k (u _ D (sub _ _ mem ⟨e.symm none⟩))
  have q := call m X Y V c₀ s₀ x e H p G z old.2 new g s i ik first
  have l₁ := size X (prefixReduct F) j (smaller_piece t) old.1
  have v : 1+(Nat.card (Option Y):ℝ) ≤ (C+1)*(1+Nat.card X:ℝ)^(1+δ) := by
    let _ := Fintype.ofFinite Y
    have w : Nat.card (Option Y) = Nat.card Y + 1 := by
      simp only [Nat.card_eq_fintype_card,Fintype.card_option]
    rw [w,Nat.cast_add_one,add_comm (1:ℝ) _,add_mul,one_mul]
    exact add_le_add l₁ (Real.one_le_rpow (by simp) (by positivity))
  refine ⟨Y,V,inferInstance,inferInstance,H,p,G,z,old.2,new,
    prefix_shelf_mono R S a f c₀ s₀ x i e G p z q ?_ ?_⟩
  have b₁ := host_substitution m₀ b₀ l (by norm_num : (1:ℝ) ≤ 2)
    (b' 2 (by norm_num) le_rfl) (by rw [le_add_iff_nonneg_right]; positivity)
    (by positivity) sz le_rfl
  exact b₁.trans (host_substitution (by positivity) (by positivity) r (by norm_num)
    (b 2 (by norm_num) le_rfl) (by simp) (by positivity) v le_rfl)
  have b₂ := host_substitution m₀ b₀ l le_rfl (b' 1 le_rfl (by norm_num))
    (by rw [le_add_iff_nonneg_right]; positivity) (by positivity) sz le_rfl
  exact b₂.trans (host_substitution (by positivity) (by positivity) r le_rfl
    (b 1 le_rfl (by norm_num)) (by simp) (by positivity) v le_rfl)

end SparseFO
