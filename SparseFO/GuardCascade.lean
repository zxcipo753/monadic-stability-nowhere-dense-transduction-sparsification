module
public import SparseFO.HostGuard

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} {T U W X Y Z : Type} {n m : ℕ}
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    [Encodable (Σ n, L n)] [ReadableKey (Σ n, L n)]
    (R : GraphReader L T) (S : GraphReader (StepSymbol L T) U)
    {w : ℕ} (a : Fits L w) (f : U ⊕ Empty ≃ Fin m)


def GuardCascade (D : StructureOn L Z) (e : Z ≃ Option X) (i : ℕ) (B : ℝ) :=
  ∃ (Y W : Type) (_ : Finite Y) (_ : Finite W)
    (H : Facts T Unit Empty Y) (p : X → Y) (G : Facts U Unit Empty W) (y : Option Y → W),
    CorrectGraph H R (prefixReduct (pushModel e D)) p ∧
    CorrectGraph G S (stepModel (pushModel e D) H p) y ∧
    HostGuard R S a f D e G p y i B

variable {K : Structures L} {k : ℕ} [∀ n, Countable (L n)] [Finite (L 0)] [Finite (Σ n, L n)]

theorem guard_cascade {d : ℕ} (large : 3 ≤ d) (arity : ∀ n, L n → n ≤ d)
    (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)
    {h : LadderBook L} (u : ∀ X D, Gamma h X D → PassesAt (UniversalSchedule a) D k)
    (sub : ∀ X D, PiecesOf K X D → Nonempty X → Gamma h X D) :
    let A := UniversalSchedule a
    ∃ (U : Type) (S : GraphReader (StepSymbol L (outputNames A k)) U)
      (m : ℕ) (f : U ⊕ Empty ≃ Fin m), ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z X : Type) [Finite X] (D : StructureOn L Z), PiecesOf K Z D →
      ∀ (e : Z ≃ Option X) (i : ℕ), FirstPass A D i →
      GuardCascade (SharedReader (WithEmpty A) (k+1)) S a f D e i (C*(1+Nat.card X:ℝ)^(2+ε)) := by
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
  obtain ⟨B,b₀,call⟩ := host_guard R S a f nd l k
  refine ⟨B*M^(2+η)*(C+1)^(2+δ),by positivity,?_⟩
  intro Z X _ D mem e i first
  let F := pushModel e D
  have t := push_piece e D mem
  obtain ⟨j,old,_,mid⟩ := (recursive_input large arity fin low ok).2.2.2 X F t
  let H := IndexedHost (WithEmpty A) (prefixReduct F) j
  let p := LocalPoint (WithEmpty A j).desc (prefixReduct F)
  let Y := SchemeVertex (WithEmpty A j) (prefixReduct F)
  let _ : Finite Y := finite_host _ _
  obtain ⟨V,_,G,z,new,g,s,sz⟩ := get _ _ mid
  have ik := first.2 k (u Z D (sub _ _ mem ⟨e.symm none⟩))
  have q := call Z X Y V D e H p G z old.2 new g s i ik first
  have l₁ := size X (prefixReduct F) j (smaller_piece t) old.1
  have v : 1+(Nat.card (Option Y):ℝ) ≤ (C+1)*(1+Nat.card X:ℝ)^(1+δ) := by
    let _ := Fintype.ofFinite Y
    have w : Nat.card (Option Y) = Nat.card Y + 1 := by
      simp only [Nat.card_eq_fintype_card,Fintype.card_option]
    rw [w,Nat.cast_add_one,add_comm (1:ℝ) _,add_mul,one_mul]
    exact add_le_add l₁ (Real.one_le_rpow (by simp) (by positivity))
  refine ⟨Y,V,inferInstance,inferInstance,H,p,G,z,old.2,new,host_guard_mono _ _ _ _ _ _ _ _ _ _ q ?_⟩
  have b₁ := host_substitution m₀ b₀ l (by norm_num : (1:ℝ) ≤ 2)
    (b' 2 (by norm_num) le_rfl) (by rw [le_add_iff_nonneg_right]; positivity)
    (by positivity) sz le_rfl
  exact b₁.trans (host_substitution (by positivity) (by positivity) r (by norm_num)
    (b 2 (by norm_num) le_rfl) (by simp) (by positivity) v le_rfl)

end SparseFO
