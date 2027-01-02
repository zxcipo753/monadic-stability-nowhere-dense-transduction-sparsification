module
public import SparseFO.HalfTransductions

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {P X : Type} {K : Structures L} {n : ℕ}

theorem two_copies_truth (D : StructureOn L X) (M : P → Finset X) (p : BlockFO L P 1 1)
    (a b : Fin n → X) (i j) :
    ChosenGraph (TwoCopies p) D (SideMarks M a b) (PutSides a b i) (PutSides a b j) ↔
    match i,j with
    | .inl u,.inr v | .inr v,.inl u => Evaluate D p M (fun _ => a u) (fun _ => b v)
    | _,_ => False := by
  have f (x y : X) : EndPair x y ∘ (Sum.elim (fun _ : Fin 1 => false) (fun _ : Fin 1 => true)) =
      Sum.elim (fun _ => x) (fun _ => y) := by funext i; cases i <;> rfl
  have g (x y : X) : EndPair y x ∘ (Sum.elim (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)) =
      Sum.elim (fun _ => x) (fun _ => y) := by funext i; cases i <;> rfl
  cases i <;> cases j <;>
    simp [ChosenGraph,PutSides,ReadEdge,TwoCopies,RealSat,Evaluate,f,g,
      show SideMarks M a b ∘ Sum.inr = M from rfl]

theorem ladder_half [Finite X] {D : StructureOn L X} (k : K X D)
    (M : P → Finset X) (p : BlockFO L P 1 1) (h : Ladder (Evaluate D p M) n) :
    HasHalf K (TwoCopies p) n := by
  obtain ⟨u,v,t⟩ := h
  let a := fun i => u i 0
  let b := fun j => v j 0
  have f (i) : (fun _ : Fin 1 => a i) = u i := funext fun j =>
    congrArg (u i) (Subsingleton.elim (0 : Fin 1) j)
  have g (j) : (fun _ : Fin 1 => b j) = v j := funext fun i =>
    congrArg (v j) (Subsingleton.elim (0 : Fin 1) i)
  have ai : Injective a := fun i j e => ladder_injective t
    ((f i).symm.trans ((congrArg (fun x _ => x) e).trans (f j)))
  have bi : Injective b := by
    intro i j e
    have q : v i = v j := (g i).symm.trans ((congrArg (fun x _ => x) e).trans (g j))
    exact le_antisymm ((t i j).mp (by rw [← q]; exact (t i i).mpr le_rfl))
      ((t j i).mp (by rw [q]; exact (t j j).mpr le_rfl))
  obtain ⟨e,m⟩ := put_sides D M p a b ai bi
  refine ⟨X,inferInstance,D,k,SideMarks M a b,e,fun i j => ?_⟩
  rw [m,m,two_copies_truth]
  cases i <;> cases j <;> simp only [Half,f,g,t]

theorem half_to_bounds (fin : ∀ X D, K X D → Finite X) (h : HalfStable K) :
    SingletonBounds K := by
  intro P _ p
  obtain ⟨n,no⟩ := h 2 (by decide) _ (TwoCopies p)
  refine ⟨n,fun X D k M u => ?_⟩
  let _ := fin X D k
  exact no (ladder_half k M p u)

theorem half_iff_singletons (fin : ∀ X D, K X D → Finite X) :
    HalfStable K ↔ SingletonBounds K := ⟨half_to_bounds fin,bounds_to_half⟩

end
end SparseFO
