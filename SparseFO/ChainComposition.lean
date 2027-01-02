module
public import SparseFO.PointedBlocks

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {P A : Type} {K : GraphOrderClass}

def SumFamily (K : GraphOrderClass) : GraphOrderClass := fun X E O =>
  ∃ S : ChainSum, K S.base S.edge S.order ∧
    (⟨X,E,O⟩ : Σ Y, (Y → Y → Prop) × (Y → Y → Prop)) =
      ⟨BlockPoint S,BlockGraph S,BlockLine S⟩

theorem pointed_factor (p : BlockFO OrderedLang P 1 1) :
    ∃ (A : Type) (_ : Finite A) (f : A → ChainTest P 2) (g : RealFO OrderedLang A Empty),
    ∀ (S : ChainSum) M (a b : Fin 1 → BlockPoint S),
      GlobalBit f g S M (a 0) (b 0) ↔ Evaluate (SumData S) p M a b := by
  let tags : BlockVars → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  obtain ⟨q,h⟩ := ordered_syntax p id tags
  obtain ⟨A,t,f,g,m⟩ := chain_factor q
  refine ⟨A,t,f,g,fun S M a b => (m S M (Duo (a 0) (b 0))).trans ?_⟩
  have w := h _ (JointGraphTable (BlockGraph S) (BlockLine S)) M (Duo (a 0) (b 0))
  have e : Duo (a 0) (b 0) ∘ tags = Sum.elim a b := by
    funext i
    rcases i with i|i <;> rw [Subsingleton.elim i 0] <;> rfl
  rw [e] at w
  exact w

theorem no_block_board [Finite P] [Finite A] (dep : MonadicallyDependent (OrderedClass K))
    (f : A → ChainTest P 2) (g : RealFO OrderedLang A Empty) :
    ∃ D : Pattern, ∀ (S : ChainSum), K S.base S.edge S.order → ∀ M,
      ¬ ShowsBits (GlobalBit f g S M) (fun i j => D.bit i j = true) := by
  let _ := Fintype.ofFinite A
  have low (st) := dependent_matrices dep A (CrossTest g st)
  have single (c) := dependent_matrices chains_dependent _ (WithinTest f c)
  unfold MatrixBound at low single
  choose l hl using low
  choose k hk using single
  let n := univ.sup l + univ.sup k + 2
  obtain ⟨D,t⟩ := owner_board n (by unfold n; omega) (A → Prop)
  refine ⟨D,?_⟩
  intro S m M w
  obtain ⟨x,y,e,⟨s,u,a,b⟩,same|cross⟩ :=
    t _ Sigma.fst (RowFlag f S M) (ColFlag f S M) w
  · obtain ⟨z,hx,hy⟩ := same
    let c := OneBlockResult f g S M z
    apply hk c _ (SlotData S z) ⟨⟨S.len z+1,rfl⟩,inferInstance⟩ (SlotMarks S M z)
    have le : k c ≤ n := by have := le_sup (f := k) (mem_univ c); unfold n; omega
    apply shrink_shreds _ le
    exact ⟨fun i _ => LocalSlot S z (x i),fun j _ => LocalSlot S z (y j),
      fun i j => (single_block f g S M _ _ z (hx i) (hy j)).trans (e i j)⟩
  apply hl (s,u) _ (OrderedData S.edge S.order) ⟨⟨_,_,m,rfl⟩,inferInstance⟩ (BaseMarks f S M)
  have le : l (s,u) ≤ n := by have := le_sup (f := l) (mem_univ (s,u)); unfold n; omega
  apply shrink_shreds _ le
  refine ⟨fun i _ => (x i).1,fun j _ => (y j).1,fun i j => ?_⟩
  have val := cross_blocks f g S M (x i) (y j) (cross i j)
  rw [a i,b j] at val
  exact val.trans (e i j)

theorem chain_composition (dep : MonadicallyDependent (OrderedClass K)) :
    MonadicallyDependent (OrderedClass (SumFamily K)) := by
  apply matrices_dependent
  intro P _ p
  obtain ⟨A,t,f,g,h⟩ := pointed_factor p
  obtain ⟨B,u⟩ := no_block_board dep f g
  by_contra none
  obtain ⟨X,D,⟨⟨E,O,⟨S,k,q⟩,rfl⟩,_⟩,M,x,y,v⟩ := matrix_unbounded none
    (fun i j => B.bit i j = true)
  cases q
  exact u S k M ⟨fun i => x i 0,fun j => y j 0,fun i j =>
    (h S M (x i) (y j)).trans (v i j)⟩

end
end SparseFO
