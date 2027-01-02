module
public import SparseFO.CodeMaps

@[expose] public section
open Filter Function
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {I A : Type} {W X : I → Type}
    {D : ∀ i, StructureOn L (W i)} {E : ∀ i, StructureOn T (X i)}
    {s : CodeTests L T A} (u : Ultrafilter I) (f : ∀ i, (A → W i) → X i)

noncomputable def LiftCode (v : A → Ultra u W) : Ultra u X :=
  LiftPoint u fun i => f i (LiftFactors v i)

theorem lift_code [Finite A] (a : ∀ i, A → W i) :
    LiftCode u f (EmbedTuple u a) = LiftPoint u (fun i => f i (a i)) :=
  (lift_equal u _ _).mpr (Eventually.mono (embed_factors u a) fun i e => congrArg (f i) e)

variable [Finite A] [∀ i, Nonempty (W i)] [∀ i, Nonempty (X i)]

theorem codes_limit (ok : ∀ i, RealizesCodes s (D i) (E i) (f i)) :
    RealizesCodes s (LimitModel D u) (LimitModel E u) (LiftCode u f) := by
  constructor
  · intro x
    choose a h using fun i => (ok i).onto (x.out i)
    exact ⟨EmbedTuple u a,(lift_code u f a).trans
      ((congrArg (LiftPoint u) (funext h)).trans (Quotient.out_eq _))⟩
  · intro a b
    have t := interp_two (D := D) u s.eq (LiftFactors a) (LiftFactors b)
    rw [factors_embed,factors_embed] at t
    exact t.trans ((mean_congr u fun i => (ok i).eq _ _).trans (lift_equal u _ _).symm)
  intro n r v
  have t := interp_limit (D := D) u (s.atom n r) (LiftFactors v)
  rw [factors_embed] at t
  have e := interp_limit (D := E) u (.atom r id) (fun i => Decoded (f i) (LiftFactors v i))
  exact t.trans ((mean_congr u fun i => (ok i).atom _ _ _).trans e.symm)

structure SortCodes (L T : ℕ → Type) (A : Type) where
  down : CodeTests L T A
  up : CodeTests T L Unit
  graph : Bare T (Unit ⊕ A)

variable {p : SortCodes L T A}

structure Presents (p : SortCodes L T A) {W X : Type} (D : StructureOn L W)
    (E : StructureOn T X) (q : (A → W) → X) (r : X → W) : Prop where
  down : RealizesCodes p.down D E q
  up : RealizesCodes p.up E D (fun v => r (v ()))
  graph : ∀ x v, Interp E p.graph (Sum.elim (Point x) v) ↔ x = q (r ∘ v)

noncomputable def LiftRead (r : ∀ i, X i → W i) (x : Ultra u X) :=
  LiftPoint u fun i => r i (x.out i)

theorem presents_limit {q : ∀ i, (A → W i) → X i} {r : ∀ i, X i → W i}
    (g : ∀ i, Presents p (D i) (E i) (q i) (r i)) :
    Presents p (LimitModel D u) (LimitModel E u) (LiftCode u q) (LiftRead u r) := by
  refine ⟨codes_limit u q (fun i => (g i).down),
    codes_limit u (fun i v => r i (v ())) (fun i => (g i).up),?_⟩
  intro x v
  have t := interp_two (D := E) u p.graph (LiftFactors (Point x)) (LiftFactors v)
  rw [factors_embed,factors_embed] at t
  have e : LiftRead u r ∘ v = EmbedTuple u (fun i => r i ∘ LiftFactors v i) := rfl
  rw [e,lift_code]
  apply t.trans
  have l := lift_equal u x.out (fun i => q i (r i ∘ LiftFactors v i))
  rw [show LiftPoint u x.out = x from Quotient.out_eq _] at l
  exact (mean_congr u fun i => (g i).graph _ _).trans l.symm

end SparseFO
