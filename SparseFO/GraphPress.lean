module
public import SparseFO.PressFinish
public import SparseFO.SyntaxCells

@[expose] public section
open Function Finset
namespace SparseFO


variable {n k m : ℕ} {P : Type}

/-- The measured prefix consists of the graph traversal, specialization,
and the numbering pass. The final field is the next machine to execute. -/
structure PressStart (n : ℕ) (P : Type) where
  syntaxWork : ℕ
  action : Press n (Assembly n P)

def openSheet (n : ℕ) (g : BitStore) (p : GraphQuestion P k) (d : ℕ)
    (r : SizedRecipe (emitQuestion p).1 0 P) (c : BinderFiles r.1) : PressStart n P :=
  let orders := saveOrders r.1 c
  let width := 20 + r.2.down + (d+1)*(3*Radius (emitQuestion p).1+2)-2
  ⟨(specializeJob p d).steps + orders.steps,
    if t : 0 < n then
      let x : Fin n := ⟨0,t⟩
      (fullRow n).thenDo fun w =>
        wrapTape x w (weave g width x r.1 orders.exec.val.down Fin.elim0 w (coldPins n P))
    else deposit (.put (.wire (.fixed (emptyQuestion p))) [])⟩

def visitHeight (n : ℕ) (g : BitStore) (p : GraphQuestion P k) :=
  findHeight n g (Radius (emitQuestion p).1)

def observedCode (n : ℕ) (g : BitStore) (p : GraphQuestion P k) :=
  (specializeJob p (visitHeight n g p).out).exec.val

abbrev SheetOrder (n : ℕ) (g : BitStore) (p : GraphQuestion P k) :=
  BinderFiles (observedCode n g p).1

def graphStart (n : ℕ) (g : BitStore) (p : GraphQuestion P k) (a : SheetOrder n g p) :=
  openSheet n g p (visitHeight n g p).out (observedCode n g p) a

def printGraph (n : ℕ) (g : BitStore) (p : GraphQuestion P k) (f : P ≃ Fin m) :=
  (binderFiles (observedCode n g p).1).map fun a =>
    stackAssembly (graphStart n g p a).action.out (fun j => (f j).val)

noncomputable def typeWork (p : GraphQuestion P k) (d : ℕ) :=
  (specializeJob p d).steps + ordersPrice ((emitQuestion p).2 d)

theorem graph_start (n : ℕ) (g : BitStore) (p : GraphQuestion P k) (a : SheetOrder n g p) :
    let j := graphStart n g p a
    j.syntaxWork ≤ typeWork p (readDepth n g p) ∧
    ∃ c : CodeOrders n g p, j.action = paperJob n g p (readDepth n g p) c := by
  revert a
  unfold graphStart SheetOrder observedCode visitHeight
  rw [(find_height n g _).1,form_value]
  intro a
  refine ⟨Nat.add_le_add_left (orders_price _ a) _,a,?_⟩
  simp only [openSheet,form_value,countedRecipe,paperJob,fieldSize,readDepth]

noncomputable def pressRate (p : GraphQuestion P k) (d : ℕ) :=
  directoryRate p d + typeWork p d

theorem add_types (n : ℕ) (g : BitStore) (p : GraphQuestion P k) (c : CodeOrders n g p) :
    buildTraffic (directoryRate p) n g p c + typeWork p (readDepth n g p) ≤
      buildTraffic (pressRate p) n g p c := by
  unfold buildTraffic pressRate
  dsimp only
  rw [add_right_comm (directoryRate p _) _ 1,add_mul (_+1) (typeWork p _)]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))) _

noncomputable def pressCells (n : ℕ) (g : BitStore) (f : P ≃ Fin m) (p : GraphQuestion P k)
    (a : SheetOrder n g p) :=
  let j := graphStart n g p a
  let y := j.action.out
  let t := stackAssembly y (fun i => (f i).val)
  (visitHeight n g p).cost+j.syntaxWork+j.action.cost +
    (assemblyMoves y+1+tapeTicks (fun _ => 0) (fun _ => 0) t)

theorem press_cells {E : Fin n → Fin n → Prop} {g : BitStore} (e : ShowsGraph g E)
    (f : P ≃ Fin m) (p : GraphQuestion P k) (a : SheetOrder n g p) :
    ∃ c : CodeOrders n g p, (graphStart n g p a).action.out = indexedPanel n g p c ∧
      pressCells n g f p a ≤ 8*setupCells (pressRate p) n g f p c := by
  obtain ⟨u,c,eq⟩ := graph_start n g p a
  obtain ⟨ok,t⟩ := paper_job e p c
  have k := (find_height n g (Radius (emitQuestion p).1)).2
  have z := add_types n g p c
  refine ⟨c,by rw [eq]; exact ok,?_⟩
  dsimp only [pressCells,setupCells,writeObject,visitHeight]
  rw [eq,ok]
  omega

end SparseFO
