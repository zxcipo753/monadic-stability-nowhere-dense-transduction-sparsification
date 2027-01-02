module
public import SparseFO.TapeLink

@[expose] public section
open Function Finset
namespace SparseFO
variable {n k m : ℕ} {P D R : Type}

theorem push_rows (a : BitStore) (d : List BitStore)
    (t : Fin m → ReadyTape n) (g : Fin m → Array Bool)
    (h : ∀ i s, (t i).foldl oneTick ⟨a,s,d⟩ = ⟨a,g i::s,d⟩)
    (l : List (Fin m)) (s : List (Array Bool)) :
    (l.reverse.flatMap t).foldl oneTick ⟨a,s,d⟩ = ⟨a,l.map g ++ s,d⟩ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons,List.flatMap_append,List.foldl_append,ih,List.flatMap_singleton,h]; rfl

theorem tape_run (p : Loaded n P) (f : P → ℕ) (a : BitStore) (v : OpenRows P)
    (h : projectsRows a f v) (s : List (Array Bool)) (d : List BitStore) :
    (tapeOf f p).foldl oneTick ⟨a,s,d⟩ = ⟨a,panelRun p v::s,d⟩ := by
  induction p generalizing a s d with
  | put b l =>
    simp only [tapeOf,List.foldl_cons,List.foldl_nil,oneTick,panelRun,projected_cell h,
      List.map_map,comp_def]
  | fetch k b l =>
    simp only [tapeOf,List.foldl_cons,List.foldl_nil,oneTick,panelRun,projected_min h]
  | mux t p q ih jh =>
    rw [tapeOf,List.foldl_append,List.foldl_append,ih _ _ _ h,jh _ _ _ h]
    simp only [List.foldl_cons,List.foldl_nil,oneTick,List.headD_cons,List.tail_cons,
      projected_port h,panelRun]
  | bank m jobs body ih tail =>
    let g := fun i => panelRun (jobs i) v
    let l := (List.finRange m).map g
    have u : l.length = m := by simp [l]
    have step : oneTick (n := n) ⟨a,l ++ s,d⟩ (.enter m) = ⟨l.toArray,s,a::d⟩ := by
      rw [oneTick,← u,List.take_left,List.drop_left]
    rw [tapeOf,List.foldl_append,List.foldl_append,List.foldl_append,
      push_rows a d _ g (fun i t => ih i f a v h t d),List.foldl_cons,List.foldl_nil,
      List.foldl_cons,List.foldl_nil,step,tail _ _ _ (range_projects g),panelRun,port_vector]
    rfl

theorem tape_answer (p : Assembly n P) (f : P → ℕ) (a : BitStore) (v : OpenRows P)
    (h : projectsRows a f v) :
    executeTape ((tapeOf f p).map relocate) a = onPanel v p := by
  rw [executeTape,tape_link,tape_run _ f a v h]; rfl

end SparseFO
