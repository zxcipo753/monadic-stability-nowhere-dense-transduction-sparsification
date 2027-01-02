module
public import SparseFO.OrderedOmission

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L T : ℕ → Type} {P : Type} {c : ℕ} {A : Structures L} {H : Structures T}
    {S : CopyScheme L T P c}

/-- The source need not be finite. Finite marks on the copied points
induce finite marks on each separate sheet of the source. -/
theorem matrix_copy [Finite P] (pos : 0 < c) (h : MatrixLow A 1 1) (g : ContainsCopy S A H) :
    MatrixLow H 1 1 := by
  intro Q _ p
  let C := Fin c
  let _ : Nonempty C := ⟨⟨0,pos⟩⟩
  let t : C × C → (Fin 1 ⊕ Fin 1) → C := fun z => Sum.elim (fun _ => z.1) (fun _ => z.2)
  have r (z) := h _ (CopyLift S p (t z))
  unfold MatrixBound at r
  choose d ban using r
  let n := univ.sup d
  by_contra bad
  obtain ⟨Y,E,m,N,w⟩ := painted_shreds bad n C
  obtain ⟨X,D,k,M,e,u⟩ := g _ _ m
  obtain ⟨a,b,x,y,hx,hy,hit⟩ := w (Prod.fst ∘ e)
  apply ban (x,y) X D k (LiftPalette M e N)
  apply shrink_shreds (d := n) _ (le_sup (f := d) (mem_univ _))
  refine ⟨fun i _ => (e (a i)).2,fun j _ => (e (b j)).2,fun i j => ?_⟩
  let v := Sum.elim (fun _ : Fin 1 => a i) (fun _ : Fin 1 => b j)
  have tags : t (x,y) = Prod.fst ∘ e ∘ v := by
    funext z; cases z
    · exact (hx i).symm
    exact (hy j).symm
  have val : Sum.elim (fun _ : Fin 1 => (e (a i)).2) (fun _ : Fin 1 => (e (b j)).2) =
      Prod.snd ∘ e ∘ v := by funext z; cases z <;> rfl
  rw [Evaluate,tags,val,copy_lift_truth u]
  exact hit i j

theorem matrix_outputs [Finite P] (pos : 0 < c) (h : MatrixLow A 1 1) (g : ContainsCopy S A H) :
    MonadicallyDependent H := by
  apply matrices_dependent
  exact matrix_copy (S := S) pos h (fun _ _ m => g _ _ m.1)

end
end SparseFO
