module
public import SparseFO.ScanRecipe

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {P I : Type} {Q l h : ℕ} {u : Bool} {F G : Ink P}

theorem plan_given (a : InputInk P F) : Plannable Q l h true F := by
  obtain ⟨i,rfl⟩ := a
  refine ⟨.read i,1,fun b => ?_⟩
  rw [buildOn,buildScan]
  exact ⟨⟨.read _ _,fun _ _ t x m => t i x (m rfl)⟩,
    by rw [arrayWork,one_mul]; exact Nat.succ_le_succ (rank_board b)⟩

theorem plan_combine [Finite I] (g : I → Ink P) (v : ∀ i, Plannable Q l h u (g i))
    (f : (I → Prop) → Prop) :
    Plannable Q l h u (fun A x => f (fun i => g i A x)) := by
  let _ := Fintype.ofFinite I
  unfold Plannable at v
  choose p c good using v
  let tab : (I → Bool) → Bool := fun a => decide (f (fun i => a i = true))
  refine ⟨.combine p tab,Fintype.card I+Fintype.card (I → Bool)+∑ i, c i,fun b => ?_⟩
  rw [buildOn,buildScan]
  refine ⟨⟨.combine _ (fun i => (good i b).1.1),?_⟩,?_⟩
  · intro a A ok x m
    rw [runMarks]
    dsimp only [tab]
    rw [decide_eq_true_eq]
    exact iff_of_eq (congrArg f (funext fun i => propext ((good i b).1.2 a A ok x m)))
  rw [arrayWork,add_mul _ _ (b.W 0+1),sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ (rank_board b)))
    (sum_le_sum fun i _ => (good i b).2)

theorem plan_binary (v : Plannable Q l h u F) (w : Plannable Q l h u G) (f : Prop → Prop → Prop) :
    Plannable Q l h u (fun A x => f (F A x) (G A x)) := by
  let g : Bool → Ink P := fun i => if i then F else G
  have y : ∀ i, Plannable Q l h u (g i) := by intro i; cases i <;> [exact w; exact v]
  exact plan_combine g y (fun p => f (p true) (p false))

theorem plan_nonempty (v : Plannable Q l h true F) (u : Bool) :
    Plannable Q l h u (fun A _ => ∃ y, A.live y ∧ F A y) := by
  obtain ⟨p,c,t⟩ := v
  refine ⟨.any p,2+c,fun b => ?_⟩
  rw [buildOn,buildScan]
  obtain ⟨e,g⟩ := t b
  refine ⟨⟨.any _ e.1,?_⟩,?_⟩
  · intro a A ok _ _
    rw [runMarks,decide_eq_true_eq]
    exact exists_congr fun x => and_congr_right fun m => e.2 a A ok x (fun _ => m)
  rw [arrayWork,add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ (rank_board b))) g

end
end SparseFO
