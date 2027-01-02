module
public import SparseFO.SparseAnswers

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable {P : Type} {K : Structures L}

theorem painted_shreds {p : BlockFO L P 1 1} (bad : ¬ MatrixBound K p)
    (n : ℕ) (C : Type) [Finite C] [Nonempty C] :
    ∃ X E, K X E ∧ ∃ M, ∀ f : X → C,
      ∃ (a : (Fin n → Prop) → X) (b : Fin n → X) (x y : C),
        (∀ i, f (a i) = x) ∧ (∀ j, f (b j) = y) ∧
        ∀ i j, Evaluate E p M (fun _ => a i) (fun _ => b j) ↔ i j := by
  let g := Fintype.equivFin (Fin n → Prop)
  let B : Pattern := ⟨_,n,fun i j => decide (g.symm i j)⟩
  obtain ⟨T,t⟩ := plain_tags B C
  obtain ⟨W,E,k,M,a,b,h⟩ := matrix_unbounded bad (fun i j => T.bit i j = true)
  refine ⟨W,E,k,M,fun f => ?_⟩
  obtain ⟨e,x,y,l,r⟩ := t (fun i => f (a i 0)) (fun i => f (b i 0))
  refine ⟨fun i => a (e.val.1 (g i)) 0,fun j => b (e.val.2 j) 0,x,y,fun _ => l _,r,?_⟩
  intro i j
  have eq (w : Fin 1 → W) : (fun _ : Fin 1 => w 0) = w :=
    funext fun z => congrArg w (Subsingleton.elim _ _)
  rw [eq,eq,h]
  simp [e.property.2,B]

theorem pool_matrices [∀ o, Nonempty (X o)] (A : ∀ o, StructureOn L (X o))
    (low : MatrixLow (RealFamily A) 1 1) : MatrixLow (RealFamily (BaseData A)) 1 1 := by
  intro P _ p
  obtain ⟨B,fin,q,t⟩ := pool_origin p
  have f := fun i => low _ (q i)
  unfold MatrixBound at f
  choose l g using f
  let _ := Fintype.ofFinite B
  let n := univ.sup l + 4
  by_contra h
  obtain ⟨_,_,⟨o,e⟩,M,u⟩ := painted_shreds h n (PoolColor P)
  cases e
  let c := PoolOrigin (X o)
  obtain ⟨a,b,x,y,hx,hy,hit⟩ := u (PoolClass c M)
  obtain ⟨ex,ey⟩ := pool_ladder (D := A o) (c := c) (M := M) (p := p)
    (x := fun i => a (fun j => i ≤ j)) (y := b) (fun _ _ => hit _ _)
    (by unfold n; omega) (u := x) (v := y) (fun _ => hx _) hy
  obtain ⟨z,hz⟩ := pool_real (x := a) (c := c) (M := M) fun i => (hx i).trans ex
  obtain ⟨r,hr⟩ := pool_real (x := b) (c := c) (M := M) fun i => (hy i).trans ey
  obtain ⟨i,hi⟩ := t _ _ (A o) c M
  apply g i _ _ (family_mem _ o) (LeftPaint M)
  apply shrink_shreds (d := n) _ (by have := le_sup (f := l) (mem_univ i); unfold n; omega)
  refine ⟨fun j _ => z j,fun k _ => r k,fun j k => (hi _).symm.trans ?_⟩
  have eq : Sum.inl (β := Depot (X o)) ∘ Sum.elim (fun _ : Fin 1 => z j) (fun _ : Fin 1 => r k) =
      Sum.elim (fun _ => a j) (fun _ => b k) := by rw [hz,hr]; funext w; cases w <;> rfl
  rw [eq]
  exact hit _ _

end
end SparseFO
