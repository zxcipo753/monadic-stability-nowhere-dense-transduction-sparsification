module
public import SparseFO.PrefixAtom

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {T P V X Y : Type} {n : ℕ}

def stepFormula (R : GraphReader L T) :
    {P V : Type} → RealFO L P V → RealFO (StepSymbol L T) P V
  | _,_,.eq i j => .eq i j
  | _,_,.mark t i => .mark t i
  | _,_,.atom r v => .subst id v (stepAtom R r)
  | _,_,.neg f => .neg (stepFormula R f)
  | _,_,.conj f g => .conj (stepFormula R f) (stepFormula R g)
  | _,_,@RealFO.allOf _ _ _ _ _ f => .allOf fun i => stepFormula R (f i)
  | _,_,@RealFO.ex _ _ _ I _ f =>
    .ex (.conj (.allOf fun i : I => stepDomain R (.inl i)) (stepFormula R f))
  | _,_,.subst g h f => .subst g h (stepFormula R f)

def stepMarks (p : X → Y) (M : P → Finset (Option X)) :=
  fun t => (M t).image (Option.map p)

theorem step_inj {p : X → Y} (u : Injective p) : Injective (Option.map p) := by
  rintro (_|x) (_|y) e <;> simp_all [u.eq_iff]

theorem step_sum {I : Type} (p : X → Y) (v : V → Option X) (a : I → Option X) :
    Sum.elim (Option.map p ∘ a) (Option.map p ∘ v) = Option.map p ∘ Sum.elim a v := by
  funext i
  cases i <;> rfl

variable (D : StructureOn L (Option X)) (G : Facts T Unit Empty Y) (p : X → Y)
    (R : GraphReader L T) (e : CorrectGraph G R (prefixReduct D) p)
include e

theorem step_formula (f : RealFO L P V) (M : P → Finset (Option X)) (v : V → Option X) :
    RealSat (stepModel D G p) (stepFormula R f) (stepMarks p M) (Option.map p ∘ v) ↔
      RealSat D f M v := by
  induction f with
  | eq i j => exact (step_inj e.1).eq_iff
  | mark t i => simp [stepFormula,RealSat,stepMarks,(step_inj e.1).eq_iff]
  | atom r w => exact step_atom D G p R e r (v ∘ w) _
  | neg f ih => exact not_congr (ih M v)
  | conj f g ih jh => exact and_congr (ih M v) (jh M v)
  | allOf f ih => exact forall_congr' fun i => ih i M v
  | subst b w f ih => exact ih (M ∘ b) (v ∘ w)
  | @ex _ _ I _ f ih =>
    simp only [stepFormula,RealSat,step_domain D G p R e,Sum.elim_inl]
    constructor
    · rintro ⟨a,h,t⟩
      choose b hb using h
      have j : Option.map p ∘ b = a := funext hb
      rw [← j,step_sum] at t
      exact ⟨b,(ih _ _).mp t⟩
    rintro ⟨b,h⟩
    exact ⟨Option.map p ∘ b,fun i => ⟨b i,rfl⟩,by rw [step_sum]; exact (ih _ _).mpr h⟩

theorem step_sentence (f : RealFO L P Empty) (M : P → Finset (Option X)) :
    RealSat (stepModel D G p) (stepFormula R f) (stepMarks p M) Empty.elim ↔
      RealSat D f M Empty.elim := by
  simpa only [show Option.map p ∘ (Empty.elim : Empty → Option X) = Empty.elim from
    funext fun i => i.elim] using step_formula D G p R e f M Empty.elim

end
end SparseFO
