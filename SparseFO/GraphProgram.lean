module
public import SparseFO.SyntaxTrace

@[expose] public section
open Function Finset
namespace SparseFO


variable {P : Type} {k n m : ℕ} {g : BitStore}
  (f : P ≃ Fin m) (p : GraphQuestion P k)

noncomputable def prepareTicks (n : ℕ) (g : BitStore) (a : SheetOrder n g p) :=
  pressTime n g f p a + installTape m (readyOutput n g f p a)

noncomputable def readTicks (t : ObjectTape n) (b : MarkInput n P) :=
  ((measuredAnswer (t.map relocate) (storeMarks f b)).1+(m+1)*(n+1))*tapeWidth m t

def PreparedTrace (n : ℕ) (g : BitStore) (a : SheetOrder n g p)
    (t : ObjectTape n) (d : ℕ) :=
  let height := visitHeight n g p
  let spec := specializeJob p height.out
  let orders := saveOrders (observedCode n g p).1 a
  let j := graphStart n g p a
  let y := j.action.out
  let s := assemblyMoves y+1
  let work := height.cost + (spec.steps + orders.steps) + j.action.cost +
    (s + tapeTicks (fun _ => 0) (fun _ => 0) t)
  PressRun height height.cost (readDepth n g p) ∧
  Formation spec spec.steps (observedCode n g p) ∧
  Formation orders orders.steps (ULift.up.{1,0} a) ∧
  PressRun j.action j.action.cost y ∧
  ReachesOutput assembleStep ([.visit (fun i => (f i).val) y],[]) s t ∧
  d = 32*work*BinaryLength (5*work+n+1)+installTape m t

def ReadTrace (t : ObjectTape n) (b : MarkInput n P) (u : Fin k → Fin n)
    (v : Bool) (d : ℕ) :=
  ∃ z : ℕ × Array Bool,
    ReachesOutput answerStep (beginAnswer (t.map relocate) (storeMarks f b)) z.1 z.2 ∧
    answerAt z.2 u = v ∧ d = (z.1+(m+1)*(n+1))*tapeWidth m t

theorem graph_program (small : k ≤ 1) :
    ∀ (K : ∀ X : Type, (X → X → Prop) → Prop), NowhereDense K → ∀ (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → Simple E →
      ∀ g, ShowsGraph g E → ∀ a : SheetOrder n g p,
      let t := readyOutput n g f p a
      let d := prepareTicks f p n g a
      PreparedTrace f p n g a t d ∧ (d:ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
      ∀ b, (readTicks f t b:ℝ) ≤ C*((n:ℝ)+1)^(1+ε) ∧ ∀ u,
        let v := answerAt (measuredAnswer (t.map relocate) (storeMarks f b)).2 u
        ReadTrace f t b u v (readTicks f t b) ∧ (v = true ↔ Sat (assignment E b) p u) := by
  intro K nd ε pos
  obtain ⟨C,h,run⟩ := (graph_interpreter f p small).2 K nd ε pos
  refine ⟨C,h,?_⟩
  intro n E m' s g e a t d
  obtain ⟨visit,_,press,write,price,read⟩ := run n E m' s g e a
  refine ⟨⟨visit,formation _,?_,press,write,rfl⟩,price,?_⟩
  · simpa only [form_value] using formation (saveOrders (observedCode n g p).1 a)
  intro b
  obtain ⟨tr,bd,ok⟩ := read b
  exact ⟨bd,fun u => ⟨⟨_,tr,rfl,rfl⟩,ok u⟩⟩

end SparseFO
