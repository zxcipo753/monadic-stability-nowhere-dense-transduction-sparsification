module
public import SparseFO.RowLedger
public import SparseFO.ShelfMount
public import SparseFO.RelayRows

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} {T U : Type} {k m : ℕ} (G : SchemeData L) [SchemeWiring G]
  (R : GraphReader L T) (S : GraphReader (StepSymbol L T) U)
  (f : U ⊕ RowPalette G ≃ Fin k)

def rowFeed (z : SliceLayout L) (i : RequestKind G) :=
  askChild z R S (wireRequest G i)

variable [Fintype (L 0)] [Encodable (L 0)]

def ShelfRows (c : SymbolIndex L) (s : InputTape m) (x : Fin m) (i : ℕ)
    {W : Type} (H : Facts U Unit Empty W) (p : Fin m → W) (A B : ℝ) :=
  ∃ (d t : ℕ) (r : RowBank G m),
    ShelfBuilt (rowFeed G R S (originalLayout L)) f H p r d ∧
    RowLedger G c s x r i t ∧ (d:ℝ) ≤ A ∧ (t:ℝ) ≤ queryCount G c s x i * B

theorem shelf_rows {K : ∀ X : Type, (X → X → Prop) → Prop}
    (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m (X Y W : Type) [Finite W] (c : SymbolIndex L)
      (s : InputTape m) (x : Fin m) (e : Fin m ≃ Option X)
      (H : Facts T Unit Empty Y) (p : X → Y) (F : Facts U Unit Empty W) (y : Option Y → W),
      let D := tapeModel c s x
      CorrectGraph H R (prefixReduct (pushModel e D)) p →
      CorrectGraph F S (stepModel (pushModel e D) H p) y →
      K _ (F.binary ()) → Simple (F.binary ()) →
      ∀ i, ShelfRows G R S f c s x i F (y ∘ Option.map p ∘ e)
        (C*((Nat.card W:ℝ)+1)^(2+ε)) (C*((Nat.card W:ℝ)+1)^(1+ε)) := by
  obtain ⟨C,h,run⟩ := shelf_mount (rowFeed G R S (originalLayout L)) f (rowQuestions G) nd pos
  refine ⟨1+C,by positivity,?_⟩
  intro m X Y W _ c s x e H p F y D old new mem j i
  have read := fun u => ask_child R S (wireRequest G u) D e H p F y old new
  have inj := new.1.comp ((step_inj old.1).comp e.injective)
  obtain ⟨d,r,pr,bd,a⟩ := run m W D F _ inj read mem j
  obtain ⟨t,trace,cost⟩ := row_ledger G c s x r i (by positivity) a
  refine ⟨d,t,r,pr,trace,bd.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)),?_⟩
  apply cost.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul,one_mul]
  exact add_le_add (Real.one_le_rpow (by simp) (by positivity)) le_rfl

theorem shelf_rows_mono (c : SymbolIndex L) (s : InputTape m) (x : Fin m) (i : ℕ)
    {W : Type} (H : Facts U Unit Empty W) (p : Fin m → W) {A B C D : ℝ}
    (r : ShelfRows G R S f c s x i H p A B) (a : A ≤ C) (b : B ≤ D) :
    ShelfRows G R S f c s x i H p C D := by
  obtain ⟨d,t,q,h,j,u,v⟩ := r
  exact ⟨d,t,q,h,j,u.trans a,v.trans (mul_le_mul_of_nonneg_left b (by positivity))⟩

end SparseFO
