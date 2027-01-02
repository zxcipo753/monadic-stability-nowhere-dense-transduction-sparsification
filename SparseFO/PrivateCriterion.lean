module
public import SparseFO.ExtractFibers

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {G : BaseFamily} {T : OrderFamily}

theorem private_conditions (nd : NowhereDense G) (present : HasVertex G) (her : HereditaryOrder T) :
    (TreeCover T (PrivateRelations G) ↔ NecessaryOrders T G) ∧
    (TreeCover T (PrivateGraphs G) ↔ NecessaryOrders T G) := by
  have pos (h : NecessaryOrders T G) :
      TreeCover T (PrivateRelations G) ∧ TreeCover T (PrivateGraphs G) :=
    h.2.elim (parallel_covers nd her) (concatenated_covers nd her h.1)
  constructor
  · refine ⟨?_,fun h => (pos h).1⟩
    rintro ⟨K,k,u,v,c,p,P,_,R,m⟩
    exact fiber_criterion p k u v her present (relational_fibers m)
  refine ⟨?_,fun h => (pos h).2⟩
  rintro ⟨K,k,u,v,c,p,P,_,R,m⟩
  exact fiber_criterion p k u v her present (graph_fibers m)

theorem degree_present (d : ℕ) : HasVertex (DegreeGraphs d) := by
  have s : Simple (fun _ _ : Unit => False) := ⟨fun _ => id,fun _ _ => id⟩
  exact ⟨Unit,inferInstance,inferInstance,_,⟨inferInstance,s,
    fun _ => ⟨∅,by simp,fun _ => False.elim⟩⟩,s⟩

theorem parallel_tall (h : AllParallel T) : Tall T :=
  fun n => ⟨_,_,h 1 n,fun i => (0,i),fun _ _ e => congrArg Prod.snd e,
    fun _ _ => ⟨fun t => ⟨rfl,t⟩,fun t => t.2⟩⟩

theorem degree_threshold (her : HereditaryOrder T) :
    (TreeCover T (PrivateRelations (DegreeGraphs 3)) ↔ AllParallel T) ∧
    (TreeCover T (PrivateGraphs (DegreeGraphs 3)) ↔ AllParallel T) ∧
    (TreeCover T (PrivateRelations (DegreeGraphs 2)) ↔ Tall T) ∧
    (TreeCover T (PrivateGraphs (DegreeGraphs 2)) ↔ Tall T) := by
  have three : NecessaryOrders T (DegreeGraphs 3) ↔ AllParallel T :=
    ⟨fun h => h.2.resolve_right subcubic_unordered,fun e => ⟨parallel_tall e,.inl e⟩⟩
  have two : NecessaryOrders T (DegreeGraphs 2) ↔ Tall T :=
    ⟨And.left,fun e => ⟨e,.inr two_ordered⟩⟩
  have a := private_conditions (degree_sparse 3) (degree_present _) her
  have b := private_conditions (degree_sparse 2) (degree_present _) her
  exact ⟨a.1.trans three,a.2.trans three,b.1.trans two,b.2.trans two⟩

/-- Both representations of private finite orders, with one and the same
criterion for all hereditary families of forest orders. -/
theorem private_orders (nd : NowhereDense G) (present : HasVertex G) :
    (MonadicallyDependent (PrivateRelations G) ∧ MonadicallyDependent (PrivateGraphs G)) ∧
    ∀ T, HereditaryOrder T →
      ((TreeCover T (PrivateRelations G) ↔ Tall T ∧ (AllParallel T ∨ OrderedBase G)) ∧
       (TreeCover T (PrivateGraphs G) ↔ Tall T ∧ (AllParallel T ∨ OrderedBase G))) ∧
      ((TreeCover T (PrivateRelations (DegreeGraphs 3)) ↔ AllParallel T) ∧
       (TreeCover T (PrivateGraphs (DegreeGraphs 3)) ↔ AllParallel T) ∧
       (TreeCover T (PrivateRelations (DegreeGraphs 2)) ↔ Tall T) ∧
       (TreeCover T (PrivateGraphs (DegreeGraphs 2)) ↔ Tall T)) :=
  ⟨private_dependence nd,fun _ her =>
    ⟨private_conditions nd present her,degree_threshold her⟩⟩

end
end SparseFO
