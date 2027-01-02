module
public import SparseFO.RackColorDeck

@[expose] public section
open Function Finset
namespace SparseFO

open Encodable
variable {L : ℕ → Type} {I A U B X V : Type} [DecidableEq I] [Fintype A] [Encodable A]
    {P : SortBook L I A} {D : StructureOn L X}

abbrev PlotLang (A : Type) (n : ℕ) := Unit ⊕ A → Fin n

def plotTable (P : SortBook L I A) : RawTable L I A (Unit ⊕ A) :=
  fun t => .allOf fun a : A => .conj (QConst (t (.inr a) = P.real))
    (.eq (.inl (),a) (.inr a,P.first))

def plotStructure (P : SortBook L I A) (D : StructureOn L X) : StructureOn (PlotLang A) (QNode P D) :=
  fun _ r v => (QLift P (plotTable P)).run D (v ∘ r)

def plotWire (h : BookWiring P) : ExprWiring (QLift P (plotTable P)) :=
  wireLift h (fun _ => .allOf fun _ => .conj wireConst .eq)

def plotDeck (c : SymbolIndex L) (h : BookWiring P) : CodeDeck (PlotLang A) I A where
  domain i := rWire c (wireDom h i)
  equal t := rWire c (wireEqual h (V := TwoRoles) (.inl ()) (.inr ()) t)
  test r t := fun f => rWire c (plotWire h (t ∘ r)) (f ∘ Prod.map r id)

omit [Encodable A] in
theorem acc_Q (c : SymbolIndex L) (H : CountModel X) {p : QExpr P V} (w : ExprWiring p)
    (t : V → I) : AccurateOn H (PresentsNode P (DecodedModel c H)) t
      (rWire c (w t)) (p.run (DecodedModel c H)) :=
  fun f u v e => (acc_wire H c (w t) f u).trans (p.sound _ _ _ v e)

theorem plot_deck (c : SymbolIndex L) (h : BookWiring P) (H : CountModel X) :
    GoodDeck H (plotDeck c h) (PresentsNode P (DecodedModel c H))
      (plotStructure P (DecodedModel c H)) where
  onto y := ⟨_,code_onto P y⟩
  domain i := (acc_wire H c (wireDom h i)).iff fun _ =>
    ⟨fun u => ⟨_,u,rfl⟩,fun ⟨_,u,_⟩ => u⟩
  equal t := acc_Q c H (wireEqual h (V := TwoRoles) (.inl ()) (.inr ())) t
  test r t f u v e := acc_Q c H (plotWire h) (t ∘ r) (f ∘ Prod.map r id) u (v ∘ r) (fun i => e (r i))

omit [Encodable A] in
theorem represented_real {i : I} {w : A → X} {x : X}
    (h : PresentsNode P D i w (QReal P D x)) : w P.first = x := by
  have e := congrArg Sigma.fst h.choose_spec
  change i = P.real at e
  subst i
  have a := h.choose
  unfold LiveCode QDom at a
  rw [ite_eq_left rfl] at a
  have eq : w = fun _ => w P.first := funext a
  apply real_inj P D
  exact (congrArg (Sigma.mk P.real) (Subtype.ext (congrArg (CodeRow P D P.real) eq.symm))).trans
    h.choose_spec

omit [Encodable A] in
theorem plot_correct (y : QNode P D) (w : A → X) :
    (QLift P (plotTable P)).run D (Sum.elim (Point y) (QReal P D ∘ w)) ↔
      PresentsNode P D y.1 w y := by
  constructor
  · rintro ⟨t,b,h,u⟩
    have e : (fun a => b (.inl (),a)) = w := by
      funext a
      exact Eq.trans (show b (.inl (),a) = b (.inr a,P.first) from (u a).2)
        (represented_real (h (.inr a)))
    have z : PresentsNode P D (t (.inl ())) (fun a => b (.inl (),a)) y := h (.inl ())
    rw [e] at z
    rwa [← show t (.inl ()) = y.1 from congrArg Sigma.fst z.choose_spec]
  intro g
  refine ⟨Sum.elim (Point y.1) (fun _ => P.real),
    fun j => Sum.elim (fun _ => w j.2) (fun a => w a) j.1,?_,?_⟩
  · rintro (⟨⟩|a)
    · exact g
    exact ⟨real_code P D _,rfl⟩
  intro a
  exact ⟨(q_const _ D _).mpr rfl,rfl⟩

end SparseFO
