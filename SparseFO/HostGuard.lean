module
public import SparseFO.MountedGuard

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} {T U W X Y Z : Type} {n m : ℕ}
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    [Encodable (Σ n, L n)] [ReadableKey (Σ n, L n)]
    (R : GraphReader L T) (S : GraphReader (StepSymbol L T) U)
    {w : ℕ} (a : Fits L w) (f : U ⊕ Empty ≃ Fin m)


def HostGuard (D : StructureOn L Z) (e : Z ≃ Option X)
    (G : Facts U Unit Empty W) (p : X → Y) (y : Option Y → W)
    (i : ℕ) (B : ℝ) :=
  FirstPass (UniversalSchedule a) D i ∧
  (∀ j ≤ i, FrontTrace R S a (originalLayout L) j) ∧
  ∀ n (v : Fin n ≃ W),
    let M := indexedMarks v (markedHost G (y ∘ Option.map p ∘ e) (Empty.elim : Empty → Finset Z))
    FinishesGuard (guardQuestion (originalLayout L) R S a) f (guardFront R S a (originalLayout L))
      (indexedEdge v G) M i B

theorem host_guard {K : ∀ X : Type, (X → X → Prop) → Prop}
    (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z X Y W : Type) [Finite W]
      (D : StructureOn L Z) (e : Z ≃ Option X)
      (H : Facts T Unit Empty Y) (p : X → Y) (G : Facts U Unit Empty W) (y : Option Y → W),
      CorrectGraph H R (prefixReduct (pushModel e D)) p →
      CorrectGraph G S (stepModel (pushModel e D) H p) y →
      K _ (G.binary ()) → Simple (G.binary ()) →
      ∀ i, i ≤ k → FirstPass (UniversalSchedule a) D i →
      HostGuard R S a f D e G p y i (C*((Nat.card W:ℝ)+1)^(2+ε)) := by
  obtain ⟨C,c,run⟩ := mounted_guard (guardQuestion (originalLayout L) R S a) f
    (guardFront R S a (originalLayout L)) (UniversalSchedule a) nd pos k
  refine ⟨C,c,?_⟩
  intro Z X Y W _ D e H p G y old new mem s i le first
  refine ⟨first,fun j _ => guard_front R S a _ j,?_⟩
  intro n v M
  exact run Z W D G (y ∘ Option.map p ∘ e) mem s i le first n v
    (fun j => guard_correct R S a j D e H p G y old new v)

theorem host_guard_mono (D : StructureOn L Z) (e : Z ≃ Option X)
    (G : Facts U Unit Empty W) (p : X → Y) (y : Option Y → W)
    (i : ℕ) {B C : ℝ} (r : HostGuard R S a f D e G p y i B) (u : B ≤ C) :
    HostGuard R S a f D e G p y i C :=
  ⟨r.1,r.2.1,fun n v => raise_guard _ _ _ (r.2.2 n v) u⟩

end SparseFO
