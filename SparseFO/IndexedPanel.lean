module
public import SparseFO.GraphAssembly
public import SparseFO.NumericFinish
public import SparseFO.NumberedMass
public import SparseFO.NumberedReadout

@[expose] public section
open Finset Function
namespace SparseFO
variable {n k : ℕ} {P : Type} {E : Fin n → Fin n → Prop} {g : BitStore}

abbrev CodeOrders (n : ℕ) (g : BitStore) (p : GraphQuestion P k) :=
  BinderFiles ((emitQuestion p).2 (readDepth n g p))

def indexedPanel (n : ℕ) (g : BitStore) (p : GraphQuestion P k) (c : CodeOrders n g p) :=
  buildPanel n g p (readDepth n g p) c

theorem read_depth (e : ShowsGraph g E) (s : Simple E) (p : GraphQuestion P k) :
    readDepth n g p = rankDepth s (FreshRun E (3*Radius (emitQuestion p).1) univ) := by
  rw [readDepth,graph_walk e s]

theorem indexed_panel (e : ShowsGraph g E) (s : Simple E) (p : GraphQuestion P k)
    (c : CodeOrders n g p) :
    let y := indexedPanel n g p c
    panelMass y = panelMass (questionPanel p s) ∧
    ∀ v, onPanel v y = onPanel v (questionPanel p s) := by
  rw [← graph_assembly p s e]
  dsimp only [indexedPanel]
  unfold CodeOrders at c
  revert c
  rw [read_depth e s p]
  intro c
  let H := FreshRun E (3*Radius (emitQuestion p).1) univ
  have h : TracksTrail g H Fin.elim0 := fun i => i.elim0
  have z : bitRow (fun _ : Fin n => true) = maskWord univ := bit_row (by simp)
  have u : fieldSize p (rankDepth s H) = requestedRadius p s := by
    simp only [fieldSize,requestedRadius,callWidth,count_recipe,Nat.add_zero,H]
  rw [buildPanel,graphAssembly]
  split
  next t =>
    let x : Fin n := ⟨0,t⟩
    let r := (emitQuestion p).2 (rankDepth s H)
    have eq := routed_program (g := g) (b := requestedRadius p s) s x r H (externalPins n P)
    dsimp only
    rw [u,z,← eq,numeric_output_mass,finish_mass,
      numbered_mass e s x r c H _ h _ (externalPins n P)]
    refine ⟨rfl,?_⟩
    intro v
    rw [numeric_finish,finish_read]
    have j := numbered_readout (b := requestedRadius p s) e s x r c H _ h (externalPins n P) v
    simp only [lower_rows]
    exact congrArg₂ rowImage (j x) (congrArg (fun a => List.map a (List.finRange n)) (funext j))
  exact ⟨rfl,fun _ => rfl⟩

end SparseFO
