module
public import SparseFO.JointPrefixes
public import SparseFO.RecipeEvaluation
public import SparseFO.BinaryDiscovery

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {K : Structures L} {S : ℕ → SchemeData L} {k w : ℕ}
  {T : Type} {J : ∀ Y : Type, (Y → Y → Prop) → Prop}

def HostSupply (K : Structures L) (R : GraphReader L T)
    (J : ∀ Y : Type, (Y → Y → Prop) → Prop) :=
  Finite T ∧ NowhereDense J ∧
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (X : Type) [Finite X] (D : StructureOn L X), K _ D →
    ∃ (Y : Type) (_ : Finite Y) (G : Facts T Unit Empty Y) (f : X → Y),
      CorrectGraph G R D f ∧ J _ (G.binary ()) ∧ Simple (G.binary ()) ∧
      (Nat.card Y:ℝ)+1 ≤ C*(1+Nat.card X:ℝ)^(1+δ)

theorem finite_positive (L : ℕ → Type) [Finite (Σ n, L n)] : Finite (PositiveSymbols L) := by
  refine Finite.of_injective (fun t : PositiveSymbols L => (⟨t.1+1,t.2⟩ : Σ n, L n)) ?_
  rintro ⟨n,x⟩ ⟨m,y⟩ e
  obtain ⟨a,b⟩ := Sigma.mk.inj e
  dsimp only at a b
  obtain rfl := Nat.succ.inj a
  rw [eq_of_heq b]

theorem supply_of_bounds [Finite (Σ n, L n)] (a : Fits L w) (low : SingletonBounds K) :
    ∃ (T : Type) (R : GraphReader L T) (J : ∀ Y : Type, (Y → Y → Prop) → Prop), HostSupply K R J := by
  let _ : ∀ n, Finite (L n) := fun n => Finite.of_injective
    (fun r => (⟨n,r⟩ : Σ n, L n)) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
  let _ : Finite (PositiveSymbols L) := finite_positive L
  let _ := Fintype.ofFinite (PositiveSymbols L)
  let _ := Encodable.ofCountable (Σ n, L n)
  let _ := Encodable.ofCountable (PositiveSymbols L)
  obtain ⟨h,m⟩ := stable_envelope low
  obtain ⟨k,ok⟩ := scheduled_description a h
  let S := UniversalSchedule a
  have sub := fun X D (g : K X D) (v : Nonempty X) => m _ _ v g
  have dec := common_decoder ok sub
  refine ⟨_,SharedReader (WithEmpty S) (k+1),_,dec.1,dec.2.1,?_⟩
  intro δ pos
  obtain ⟨C,c,sz⟩ := scheduled_vertices ok sub pos
  refine ⟨C,c,?_⟩
  intro X _ D e
  obtain ⟨i,a,t,_⟩ := dec.2.2.2 X D e
  obtain ⟨fin,s⟩ := dec.2.2.1 _ _ t
  exact ⟨_,fin,_,_,a.2,t,s,sz _ _ i e a.1⟩

theorem recursive_supply [Finite (Σ n, L n)] [Fintype (PositiveSymbols L)]
    [∀ n, Countable (L n)] [Finite (L 0)] {a : ℕ} (b : 3 ≤ a)
    (arity : ∀ n, L n → n ≤ a) (fin : ∀ X D, K X D → Finite X)
    (low : HalfStable K) (ok : CommonDecoder S k (PiecesOf K)) :
    ∃ (T : Type) (R : GraphReader (StepSymbol L (outputNames S k)) T) (J : ∀ Y : Type, (Y → Y → Prop) → Prop),
      HostSupply (PrefixSteps S k K) R J := by
  obtain ⟨bound,f,st,_⟩ := recursive_input b arity fin low ok
  have fit : Fits (StepSymbol L (outputNames S k)) (a-2) :=
    fun n r => by have := bound _ r; omega
  exact supply_of_bounds fit (half_to_bounds prefix_steps_finite st)

end
end SparseFO
