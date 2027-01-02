module
public import SparseFO.PrefixGuard

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {T P X Y : Type} {n : ℕ}
variable (D : StructureOn L (Option X)) (G : Facts T Unit Empty Y) (p : X → Y)

def maskTest (J : Finset (Fin n)) : RealFO (StepSymbol L T) P (Fin n) :=
  .allOf fun i => Toggle (i ∈ J) (wasOld i)

theorem mask_test (J : Finset (Fin n)) (v : Fin n → Option X) (M : P → Finset (Option Y)) :
    RealSat (stepModel D G p) (maskTest J) M (Option.map p ∘ v) ↔ J = freshMask v := by
  simp only [maskTest,RealSat,toggle_correct,wasOld,stepModel,Function.comp_apply]
  rw [Finset.ext_iff]
  apply forall_congr'
  intro i
  cases h : v i <;> simp [freshMask,h]

variable (R : GraphReader L T)
def readCase (r : L n) (J : Finset (Fin n)) : RealFO (StepSymbol L T) P (Fin n) :=
  if h : J.Nonempty then .atom (.cut r J h) (fun i => ((cutIndex J).symm i).val)
  else oldTest (R.read n r)

def stepAtom (r : L n) : RealFO (StepSymbol L T) P (Fin n) :=
  .allOf fun J => .neg (.conj (maskTest J) (.neg (readCase R r J)))

variable (e : CorrectGraph G R (prefixReduct D) p)
include e

theorem read_case (r : L n) (v : Fin n → Option X) (M : P → Finset (Option Y)) :
    RealSat (stepModel D G p) (readCase R r (freshMask v)) M (Option.map p ∘ v) ↔ D n r v := by
  rw [readCase]
  split
  next h =>
    rw [RealSat,stepModel]
    have eq (i : OldPosition (freshMask v)) :
        ((Option.map p ∘ v) ∘ (fun j => ((cutIndex (freshMask v)).symm j).val))
            (cutIndex (freshMask v) i) = some (p (oldPayload v i)) := by
      simp only [Function.comp_apply,Equiv.symm_apply_apply]
      exact congrArg (Option.map p) (show some (oldPayload v i) = v i from Option.some_get _).symm
    constructor
    · rintro ⟨w,b,t⟩
      have a : w = oldPayload v := funext fun i => e.1 (Option.some.inj ((b i).symm.trans (eq i)))
      rwa [a,splice_tuple] at t
    exact fun t => ⟨oldPayload v,eq,by rwa [splice_tuple]⟩
  next h =>
    let w := fun i => oldPayload v ⟨i,fun a => h ⟨i,a⟩⟩
    have a : some ∘ w = v := funext fun _ => Option.some_get _
    have b : Option.map p ∘ v = some ∘ (p ∘ w) := by
      exact congrArg (fun z => Option.map p ∘ z) a.symm
    rw [b,old_test,e.2.2,prefixReduct,a]

theorem step_atom (r : L n) (v : Fin n → Option X) (M : P → Finset (Option Y)) :
    RealSat (stepModel D G p) (stepAtom R r) M (Option.map p ∘ v) ↔ D n r v := by
  simp only [stepAtom,RealSat,mask_test,not_and,not_not,forall_eq]
  exact read_case D G p R e r v M

end
end SparseFO
