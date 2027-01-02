module
public import SparseFO.TapeCode

@[expose] public section
open Function Finset
namespace SparseFO
variable {n k m : ℕ} {P D R : Type}

theorem number_port (f : P → ℕ) (t : SourcePin n P) :
    portLink (numberPort f t) = numberPort f (portLink t) := by cases t <;> rfl

theorem number_cell (f : P → ℕ) (c : CellMux P (PinCode n)) :
    linkCell (numberCell f c) = numberCell f (linkCell c) := by
  induction c with
  | wire => simp only [numberCell,linkCell,number_port]
  | mux _ _ _ a b => simp only [numberCell,linkCell,number_port,a,b]

theorem tape_link (p : Assembly n P) (f : P → ℕ) :
    (tapeOf f p).map relocate = tapeOf f (loadPanel p) := by
  induction p with
  | put b l => simp only [tapeOf,List.map_cons,List.map_nil,relocate,loadPanel,List.map_map,
      comp_def,number_cell]
  | fetch k b l => simp only [tapeOf,List.map_cons,List.map_nil,relocate,loadPanel,List.map_map,
      comp_def,namedPort,numberPair,number_port]
  | mux t p q ih jh =>
    simp only [tapeOf,List.map_append,List.map_cons,List.map_nil,relocate,loadPanel,number_port,ih,jh]
  | bank m jobs body ih tail =>
    simp only [tapeOf,List.map_append,List.map_cons,List.map_nil,relocate,loadPanel,port_vector,
      List.map_flatMap,ih,tail]

def projectsRows (a : BitStore) (f : P → ℕ) (v : OpenRows P) :=
  ∀ i j, readStore a (f i) j = v i j

variable {f : P → ℕ} {v : OpenRows P} {a : BitStore}

theorem projected_port (h : projectsRows a f v) (t : WirePort P ℕ) :
    portRead (readStore a) (numberPort f t) = portRead v t := by
  cases t with
  | fixed => rfl
  | get i x => exact h i x

theorem projected_cell (h : projectsRows a f v) (c : CellMux P ℕ) :
    evalCell (readStore a) (numberCell f c) = evalCell v c := by
  induction c with
  | wire => simp only [evalCell,numberCell,projected_port h]
  | mux _ _ _ ih jh => simp only [evalCell,numberCell,projected_port h,ih,jh]

theorem projected_min (h : projectsRows a f v) (l : List (Fin n × WirePort P ℕ)) :
    minPort (readStore a) (l.map (numberPair f)) = minPort v l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rcases z with ⟨x,t⟩
    simp only [List.map_cons,numberPair,minPort,projected_port h,ih]

theorem range_projects (g : Fin m → Array Bool) :
    projectsRows ((List.finRange m).map g).toArray Fin.val (fun i => rowRead (g i)) := by
  intro i j
  simp [readStore,i.isLt]

end SparseFO
