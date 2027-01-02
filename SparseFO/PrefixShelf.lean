module
public import SparseFO.ShelfRows
public import SparseFO.HostGuard

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} {T U : Type} {w m b : ℕ}
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    [Encodable (Σ n, L n)] [ReadableKey (Σ n, L n)] [Fintype (L 0)] [Encodable (L 0)]
    (R : GraphReader L T) (S : GraphReader (StepSymbol L T) U)
    (a : Fits L w) (f : U ⊕ Empty ≃ Fin b)

noncomputable def rowAddress (a : Fits L w) (f : U ⊕ Empty ≃ Fin b) (i : ℕ) :
    U ⊕ RowPalette (UniversalSchedule a i) ≃ Fin (Nat.card (U ⊕ RowPalette (UniversalSchedule a i))) := by
  let _ : Finite (U ⊕ Empty) := Finite.of_injective f f.injective
  let _ : Finite U := Finite.of_injective (Sum.inl : U → U ⊕ Empty) Sum.inl_injective
  exact Finite.equivFin _

def PrefixShelf (c : SymbolIndex L) (s : InputTape m) (x : Fin m) (i : ℕ)
    {X Y W : Type} (e : Fin m ≃ Option X) (H : Facts U Unit Empty W)
    (p : X → Y) (y : Option Y → W) (A B : ℝ) :=
  HostGuard R S a f (tapeModel c s x) e H p y i A ∧
  ShelfRows (UniversalSchedule a i) R S (rowAddress a f i) c s x i H (y ∘ Option.map p ∘ e) A B

theorem prefix_shelf {K : ∀ X : Type, (X → X → Prop) → Prop}
    (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m (X Y W : Type) [Finite W] (c : SymbolIndex L)
      (s : InputTape m) (x : Fin m) (e : Fin m ≃ Option X)
      (H : Facts T Unit Empty Y) (p : X → Y) (F : Facts U Unit Empty W) (y : Option Y → W),
      let D := tapeModel c s x
      CorrectGraph H R (prefixReduct (pushModel e D)) p →
      CorrectGraph F S (stepModel (pushModel e D) H p) y →
      K _ (F.binary ()) → Simple (F.binary ()) →
      ∀ i, i ≤ k → FirstPass (UniversalSchedule a) D i →
      PrefixShelf R S a f c s x i e F p y (C*((Nat.card W:ℝ)+1)^(2+ε))
        (C*((Nat.card W:ℝ)+1)^(1+ε)) := by
  obtain ⟨C,h,run⟩ := host_guard R S a f nd pos k
  choose B r rows using fun j => shelf_rows (UniversalSchedule a j) R S (rowAddress a f j) nd pos
  have nn := sum_nonneg (s := Icc 0 k) (fun j _ => r j)
  refine ⟨C+∑ j ∈ Icc 0 k, B j,add_nonneg h nn,?_⟩
  intro m X Y W _ c s x e H p F y D old new mem j i ik first
  have g := run _ _ _ _ D e H p F y old new mem j i ik first
  have q := rows i m X Y W c s x e H p F y old new mem j i
  have le := (single_le_sum (f := B) (fun l _ => r l) (mem_Icc.mpr ⟨Nat.zero_le i,ik⟩)).trans
    (le_add_of_nonneg_left h)
  exact ⟨host_guard_mono _ _ _ _ _ _ _ _ _ _ g (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right nn) (by positivity)),
    shelf_rows_mono _ _ _ _ _ _ _ _ _ _ q (mul_le_mul_of_nonneg_right le (by positivity))
      (mul_le_mul_of_nonneg_right le (by positivity))⟩

theorem prefix_shelf_mono (c : SymbolIndex L) (s : InputTape m) (x : Fin m) (i : ℕ)
    {X Y W : Type} (e : Fin m ≃ Option X) (H : Facts U Unit Empty W)
    (p : X → Y) (y : Option Y → W) {A B C D : ℝ}
    (t : PrefixShelf R S a f c s x i e H p y A B) (u : A ≤ C) (v : B ≤ D) :
    PrefixShelf R S a f c s x i e H p y C D :=
  ⟨host_guard_mono _ _ _ _ _ _ _ _ _ _ t.1 u,shelf_rows_mono _ _ _ _ _ _ _ _ _ _ t.2 u v⟩

end SparseFO
