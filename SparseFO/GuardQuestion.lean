module
public import SparseFO.SliceLayout
public import SparseFO.UniformCompiler
public import SparseFO.GraphProgram

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} {T U P W X Y Z : Type} {n : ℕ}
  (z : SliceLayout L) (R : GraphReader L T) (S : GraphReader (StepSymbol L T) U)

/-- A request is translated only when it is issued. -/
def askChild {p : RealFO L P Empty} (d : Wiring p) : Feed (GraphQuestion (U ⊕ P) 0) :=
  (relayJob S (placedWire z R d) id (n := 0) Empty.elim).code

theorem ask_child {p : RealFO L P Empty} (d : Wiring p)
    (D : StructureOn L Z) (e : Z ≃ Option X) (H : Facts T Unit Empty Y)
    (a : X → Y) (G : Facts U Unit Empty W) (y : Option Y → W)
    (old : CorrectGraph H R (prefixReduct (pushModel e D)) a)
    (new : CorrectGraph G S (stepModel (pushModel e D) H a) y) :
    ReadsThrough D G (y ∘ Option.map a ∘ e) p (askChild (originalLayout L) R S d).result := by
  refine ⟨new.1.comp ((step_inj old.1).comp e.injective),fun M => ?_⟩
  rw [← twice_marks,askChild,BinJob.ok]
  have r := relay_truth S new (stepMarks a (pushMarks e M))
    (placedWire (originalLayout L) R d) id (n := 0) Empty.elim Empty.elim Fin.elim0 (fun i => i.elim)
  exact r.trans (by rw [comp_id,placed_eq,step_sentence _ _ _ R old,push_empty])

variable [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    [Encodable (Σ n, L n)] [ReadableKey (Σ n, L n)]
    {w : ℕ} (a : Fits L w)

def issueGuard (v : Installer L) : Feed (GraphQuestion (U ⊕ Empty) 0) :=
  letI := v.2
  askChild z R S (wireOK v.2.data)

def currentGuard (i : ℕ) :=
  issueGuard z R S (readSchedule a i).code.value

def guardQuestion (i : ℕ) := (currentGuard z R S a i).result

theorem current_guard (i : ℕ) :
    guardQuestion z R S a i = (askChild z R S (wireOK (wireSchedule a i).data)).result := by
  unfold guardQuestion currentGuard
  rw [Stock.ok]
  rfl

theorem guard_correct (i : ℕ)
    (D : StructureOn L Z) (e : Z ≃ Option X) (H : Facts T Unit Empty Y)
    (p : X → Y) (G : Facts U Unit Empty W) (y : Option Y → W)
    (old : CorrectGraph H R (prefixReduct (pushModel e D)) p)
    (new : CorrectGraph G S (stepModel (pushModel e D) H p) y)
    (v : Fin n ≃ W) :
    let M := indexedMarks v (markedHost G (y ∘ Option.map p ∘ e) (Empty.elim : Empty → Finset Z))
    Sat (assignment (indexedEdge v G) M) (guardQuestion (originalLayout L) R S a i) Fin.elim0 ↔
      PassesAt (UniversalSchedule a) D i := by
  intro M
  rw [current_guard]
  have h := (ask_child R S (wireOK (wireSchedule a i).data) D e H p G y old new).2 Empty.elim
  have u := indexed_truth v (markedHost G (y ∘ Option.map p ∘ e) Empty.elim)
    (askChild (originalLayout L) R S (wireOK (wireSchedule a i).data)).result Fin.elim0
  rw [show v ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → W) from funext fun j => j.elim0] at u
  exact u.trans h

end SparseFO
