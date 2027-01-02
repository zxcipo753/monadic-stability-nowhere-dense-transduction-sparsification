module
public import SparseFO.RelayQuestion
public import SparseFO.TwiceDecoded
public import SparseFO.RelayRows

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} {T P V U X Y Z W : Type} {n : ℕ}

def wireOld : {k : ℕ} → (p : GraphQuestion T k) → Wiring (oldTest (L := L) (P := P) p)
  | _,.eq .. => .eq
  | _,.unary .. | _,.binary .. => .atom
  | _,.bit i => i.elim
  | _,.neg p => .neg (wireOld p)
  | _,.conj p q => .conj (wireOld p) (wireOld q)
  | _,.ex p => .ex (.conj .atom (.subst (wireOld p)))

variable (R : GraphReader L T)
noncomputable def wireMask (J : Finset (Fin n)) : Wiring (maskTest (L := L) (T := T) (P := P) J) :=
  .allOf fun i => by
    by_cases h : i ∈ J
    · rw [Toggle,ite_eq_left h]
      exact .neg .atom
    rw [Toggle,ite_eq_right h]
    exact .atom

noncomputable def wireCase (r : L n) (J : Finset (Fin n)) : Wiring (readCase (P := P) R r J) := by
  unfold readCase
  split
  · exact .atom
  exact wireOld _

noncomputable def wireExtension : {P V : Type} → {p : RealFO L P V} → Wiring p → Wiring (stepFormula R p)
  | _,_,_,.eq => .eq
  | _,_,_,.mark => .mark
  | _,_,_,@Wiring.atom _ _ _ _ r _ =>
    .subst (.allOf fun J => .neg (.conj (wireMask J) (.neg (wireCase R r J))))
  | _,_,_,.neg p => .neg (wireExtension p)
  | _,_,_,.conj p q => .conj (wireExtension p) (wireExtension q)
  | _,_,_,@Wiring.allOf _ _ _ I _ _ _ f => .allOf (J := I) fun i => wireExtension (f i)
  | _,_,_,@Wiring.ex _ _ _ I _ _ _ p => .ex (J := I) (.conj (.allOf fun _ => .neg (.conj .atom
      (.neg (.subst (wireOld R.domain))))) (wireExtension p))
  | _,_,_,.subst p => .subst (wireExtension p)

variable (S : GraphReader (StepSymbol L T) U) {p : RealFO L P Empty} (d : Wiring p)

noncomputable def doubleRelay := relay S (wireExtension R d) id (n := 0) Empty.elim

theorem double_relay (D : StructureOn L Z) (e : Z ≃ Option X) (H : Facts T Unit Empty Y)
    (a : X → Y) (G : Facts U Unit Empty W) (z : Option Y → W)
    (old : CorrectGraph H R (prefixReduct (pushModel e D)) a)
    (new : CorrectGraph G S (stepModel (pushModel e D) H a) z) :
    ReadsThrough D G (z ∘ Option.map a ∘ e) p (doubleRelay R S d) := by
  refine ⟨new.1.comp ((step_inj old.1).comp e.injective),fun M => ?_⟩
  rw [← twice_marks]
  have r := relay_truth S new (stepMarks a (pushMarks e M)) (wireExtension R d)
    id (n := 0) Empty.elim Empty.elim Fin.elim0 (fun i => i.elim)
  rw [comp_id,step_sentence _ _ _ R old,push_empty] at r
  exact r

end SparseFO
