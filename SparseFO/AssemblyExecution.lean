module
public import SparseFO.AssemblyStack

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m : ℕ} {P : Type}

theorem writer_correct (p : Assembly n P) (f : P → ℕ) : WriterCorrect f p := by
  induction p with
  | put | fetch =>
    intro t l k y h
    rw [assemblyMoves,Nat.one_add]
    rw [tapeOf] at h
    exact .next rfl h
  | mux z p q a b =>
    intro t l k y h
    rw [tapeOf,List.append_assoc,List.append_assoc,List.singleton_append] at h
    rw [assemblyMoves,Nat.succ_add,add_assoc]
    exact .next rfl (b f _ _ _ _ (a f _ _ _ _ h))
  | bank m jobs body ih next =>
    intro t l k y h
    rw [tapeOf,List.append_assoc,List.append_assoc,List.append_assoc,
      List.singleton_append,List.singleton_append] at h
    have b := batch_execution f jobs (fun i => ih i f) (List.finRange m)
      t _ k y h
    rw [mapped_tally] at b
    have a := next Fin.val (.issue m :: .batch f m jobs (List.finRange m) :: t)
      (.leave :: l) _ y (.next rfl b)
    rw [assemblyMoves,show ∀ x z : ℕ, x+z+3+k = (x+((z+1+k)+1))+1 by intros; omega]
    exact .next rfl a

theorem assembly_execution (p : Assembly n P) (f : P → ℕ) :
    ReachesOutput assembleStep ([.visit f p],[]) (assemblyMoves p+1) (tapeOf f p) :=
  writer_correct p f [] [] 1 _ (by rw [List.append_nil]; exact .last rfl)

def stackAssembly (p : Assembly n P) (f : P → ℕ) : ObjectTape n :=
  runUntil assembleStep ([.visit f p],[]) ⟨_,_,assembly_execution p f⟩

theorem stack_assembly (p : Assembly n P) (f : P → ℕ) :
    stackAssembly p f = tapeOf f p := run_until _ (assembly_execution p f)

theorem stack_ticks (p : Assembly n P) (f : P → ℕ) :
    let z := stackAssembly p f
    ReachesOutput assembleStep ([.visit f p],[]) (assemblyMoves p+1) z ∧
      assemblyMoves p + 1 + tapeTicks (fun _ => 0) (fun _ => 0) z ≤
      5 * (panelVisits (fun _ => 0) (fun _ => 0) p + 1) := by
  rw [stack_assembly]
  refine ⟨assembly_execution p f,?_⟩
  have := assembly_moves p
  have := tape_ticks (fun _ => 0) (fun _ => 0) p f
  omega

end SparseFO
