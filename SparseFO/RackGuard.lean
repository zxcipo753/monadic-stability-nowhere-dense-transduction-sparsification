module
public import SparseFO.RackOrder
public import SparseFO.HostGuard

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} {T U P W X Y Z : Type} {n : ℕ}
  (R : GraphReader L T) (S : GraphReader (StepSymbol L T) U)

theorem numeric_child {p : RealFO L P Empty} (d : Wiring p)
    (D : StructureOn L Z) (e : Z ≃ Option X) (H : Facts T Unit Empty Y)
    (a : X → Y) (G : Facts U Unit Empty W) (y : Option Y → W)
    (old : CorrectGraph H R (prefixReduct (pushModel e D)) a)
    (new : CorrectGraph G S (numericStep (pushModel e D) H a) y) :
    ReadsThrough D G (y ∘ Option.map a ∘ e) p (askChild (numericLayout L) R S d).result := by
  refine ⟨new.1.comp ((step_inj old.1).comp e.injective),fun M => ?_⟩
  rw [← twice_marks,askChild,BinJob.ok]
  have r := relay_truth S new (stepMarks a (pushMarks e M))
    (placedWire (numericLayout L) R d) id (n := 0) Empty.elim Empty.elim Fin.elim0 (fun i => i.elim)
  exact r.trans (by rw [comp_id,restore_slots,restore_placed,placed_eq,step_sentence _ _ _ R old,push_empty])

variable [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    [Encodable (Σ n, L n)] [ReadableKey (Σ n, L n)]
    {w : ℕ} (a : Fits L w)

theorem numeric_correct (i : ℕ)
    (D : StructureOn L Z) (e : Z ≃ Option X) (H : Facts T Unit Empty Y)
    (p : X → Y) (G : Facts U Unit Empty W) (y : Option Y → W)
    (old : CorrectGraph H R (prefixReduct (pushModel e D)) p)
    (new : CorrectGraph G S (numericStep (pushModel e D) H p) y)
    (v : Fin n ≃ W) :
    let M := indexedMarks v (markedHost G (y ∘ Option.map p ∘ e) (Empty.elim : Empty → Finset Z))
    Sat (assignment (indexedEdge v G) M) (guardQuestion (numericLayout L) R S a i) Fin.elim0 ↔
      PassesAt (UniversalSchedule a) D i := by
  intro M
  rw [current_guard]
  have h := (numeric_child R S (wireOK (wireSchedule a i).data) D e H p G y old new).2 Empty.elim
  have u := indexed_truth v (markedHost G (y ∘ Option.map p ∘ e) Empty.elim)
    (askChild (numericLayout L) R S (wireOK (wireSchedule a i).data)).result Fin.elim0
  rw [show v ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → W) from funext fun j => j.elim0] at u
  exact u.trans h

variable {m : ℕ} (f : U ⊕ Empty ≃ Fin m)

def NumericGuard (D : StructureOn L Z) (e : Z ≃ Option X)
    (G : Facts U Unit Empty W) (p : X → Y) (y : Option Y → W)
    (i : ℕ) (B : ℝ) :=
  FirstPass (UniversalSchedule a) D i ∧
  (∀ j ≤ i, FrontTrace R S a (numericLayout L) j) ∧
  ∀ n (v : Fin n ≃ W),
    let M := indexedMarks v (markedHost G (y ∘ Option.map p ∘ e) (Empty.elim : Empty → Finset Z))
    FinishesGuard (guardQuestion (numericLayout L) R S a) f (guardFront R S a (numericLayout L))
      (indexedEdge v G) M i B

theorem numeric_guard {K : ∀ X : Type, (X → X → Prop) → Prop}
    (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z X Y W : Type) [Finite W]
      (D : StructureOn L Z) (e : Z ≃ Option X)
      (H : Facts T Unit Empty Y) (p : X → Y) (G : Facts U Unit Empty W) (y : Option Y → W),
      CorrectGraph H R (prefixReduct (pushModel e D)) p →
      CorrectGraph G S (numericStep (pushModel e D) H p) y →
      K _ (G.binary ()) → Simple (G.binary ()) →
      ∀ i, i ≤ k → FirstPass (UniversalSchedule a) D i →
      NumericGuard R S a f D e G p y i (C*((Nat.card W:ℝ)+1)^(2+ε)) := by
  obtain ⟨C,c,run⟩ := mounted_guard (guardQuestion (numericLayout L) R S a) f
    (guardFront R S a (numericLayout L)) (UniversalSchedule a) nd pos k
  refine ⟨C,c,?_⟩
  intro Z X Y W _ D e H p G y old new mem s i le first
  refine ⟨first,fun j _ => guard_front R S a _ j,?_⟩
  intro n v M
  exact run Z W D G (y ∘ Option.map p ∘ e) mem s i le first n v
    (fun j => numeric_correct R S a j D e H p G y old new v)

end SparseFO
