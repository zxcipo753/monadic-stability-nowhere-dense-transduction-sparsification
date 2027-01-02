module
public import SparseFO.ReadSelected

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X P : Type} {c : ℕ} {K : GraphOrderClass} {G : BaseFamily}
  {T : OrderFamily} {R : FiberReader P c}

def HasVertex (G : BaseFamily) :=
  ∃ (X : Type) (_ : Finite X) (_ : Nonempty X) (E : X → X → Prop), G X E ∧ Simple E

theorem fibers_tall [Finite P] (k : OrderedHosts K) (nd : NowhereDense (ForgetOrder K))
    (host : ∀ X E O, K X E O → T X O) (present : HasVertex G)
    (long : LongFibers K G R) : Tall T := by
  obtain ⟨X,_,pos,F,m,u⟩ := present
  intro h
  by_contra no
  obtain ⟨S,l,g⟩ := all_tests_bound k nd R 0 h
  let I := Fin c × (↥S → Prop)
  obtain ⟨Y,E,O,v,⟨d⟩⟩ := long X F m u (FiberSize c l (Fintype.card I))
  have := k.finite _ _ _ v
  have empty (y : Y) : ¬ CoreAt O h y :=
    fun q => no ⟨_,_,host _ _ _ v,core_chain (k.order _ _ _ v) q⟩
  let b : Y → Fin (0+1) := fun _ => 0
  have colors : ChainColors O h b := fun y _ p => (empty y p).elim
  obtain ⟨key,e⟩ := empty_keys (CoreData E O h b d.marks) S {y | CoreAt O h y} empty
  obtain ⟨i,t⟩ := avoid_keys d g v colors key e pos.some (univ : Finset I)
    (by rw [card_univ])
  exact t (mem_univ _)

theorem colored_finite {w h : ℕ} : ∀ Y D, CoreModels K P w h Y D → Finite Y := by
  rintro _ _ ⟨_,_,u,_⟩; exact u

theorem fibers_ordered [Finite P] (pos : 0 < c) (k : OrderedHosts K)
    (nd : NowhereDense (ForgetOrder K)) (host : ∀ X E O, K X E O → T X O)
    (her : HereditaryOrder T) (no : ¬ AllParallel T) (long : LongFibers K G R) :
    OrderedBase G := by
  unfold AllParallel at no
  push Not at no
  obtain ⟨w,h,f⟩ := no
  obtain ⟨S,l,u⟩ := all_tests_bound k nd R w h
  obtain ⟨p,r⟩ := uniform_compare S h
  let A := CoreModels K P w h
  let image := CopyImage (ReadOrderedBase R p) A
  let H : GraphOrderClass := fun X E O => G X E ∧ Finite X ∧ Simple E ∧ StrictLine O ∧
    image X (OrderedData E O)
  refine ⟨H,⟨fun _ _ _ m => m.2.1,fun _ _ _ m => m.2.2.1,?_,?_⟩,?_,fun _ _ _ m => ⟨m.1,m.2.2.2.1⟩⟩
  · intro X E O m
    have o := m.2.2.2.1
    refine ⟨o.1,fun a b => o.2.1 _ _ _ a b,?_⟩
    intro x y z _ _
    by_cases e : x = y
    · exact .inr (.inl e)
    exact (o.2.2 _ _ e).imp id Or.inr
  · apply copy_dependent (T := ReadOrderedBase R p) pos (core_dependent k w h) colored_finite
    rintro _ _ ⟨_,_,m,rfl⟩
    exact m.2.2.2.2
  intro X _ F m s
  let _ := Fintype.ofFinite X
  obtain ⟨Y,E,O,v,⟨d⟩⟩ := long X F m s (FiberSize c l (Fintype.card X))
  have := k.finite _ _ _ v
  have o := k.order _ _ _ v
  obtain ⟨b,g⟩ := color_core o (w := w) (h := h) (fun q => f (her _ _ _ _ (host _ _ _ v) q))
  obtain ⟨z,t⟩ := choose_base_line d h b p u v g (r _ _ _ _ _ o g) le_rfl
  exact ⟨_,m,inferInstance,s,t,Y,_,⟨E,O,inferInstance,b,d.marks,v,g,rfl⟩,
    _,_,read_selected d z h b p⟩

def NecessaryOrders (T : OrderFamily) (G : BaseFamily) :=
  Tall T ∧ (AllParallel T ∨ OrderedBase G)

theorem fiber_criterion [Finite P] (pos : 0 < c) (k : OrderedHosts K)
    (nd : NowhereDense (ForgetOrder K)) (host : ∀ X E O, K X E O → T X O)
    (her : HereditaryOrder T) (present : HasVertex G) (long : LongFibers K G R) :
    NecessaryOrders T G :=
  ⟨fibers_tall k nd host present long,
    or_iff_not_imp_left.mpr fun no => fibers_ordered pos k nd host her no long⟩

end
end SparseFO
