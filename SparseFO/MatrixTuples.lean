module
public import SparseFO.MixedColumns

@[expose] public section
open Function Finset Filter
open scoped Classical
namespace SparseFO
variable {X I J P : Type} {L : ℕ → Type} {K : Structures L} {n m : ℕ}

def RowDiff (f : BlockFO L P m (n+1)) : BlockFO L (Unit ⊕ (Fin m ⊕ P)) m n :=
  .ex (I := Unit) (.conj (.mark (.inl ()) (.inl ()))
    (.conj (.subst (Sum.inr ∘ Sum.inr) (SplitLast m n) f)
      (.neg (.subst Sum.inr (Sum.elim (fun j => .inr (.inr j)) (fun _ => .inl ())) (FrozenA f)))))

theorem row_diff (D : StructureOn L X) (f : BlockFO L P m (n+1)) (M : P → Finset X)
    (b : Fin m → X) (S : Finset X) :
    Evaluate D (RowDiff f) (Sum.elim (fun _ => S) (Names b M)) =
      CompareRow (ThreeBlocks D f M) b S := by
  funext a y
  apply propext
  have l (z : Unit → X) :
      Sum.elim z (Sum.elim a y) ∘ SplitLast m n = Sum.elim a (Fin.cons (z ()) y) := by
    funext i
    rcases i with i|j
    · rfl
    cases j using Fin.cases <;> rfl
  have r (z : Unit → X) : Sum.elim z (Sum.elim a y) ∘
      Sum.elim (fun j => .inr (.inr j)) (fun _ : Fin 1 => .inl ()) =
      Sum.elim y (fun _ => z ()) := by funext i; cases i <;> rfl
  simp only [Evaluate,RowDiff,RealSat,Sum.elim_inl,l,r]
  constructor
  · rintro ⟨z,h,p,q⟩
    exact ⟨z (),h,p,fun t => q ((frozen_a D f M b y (z ())).mpr t)⟩
  rintro ⟨z,h,p,q⟩
  exact ⟨fun _ => z,h,p,fun t => q ((frozen_a D f M b y z).mp t)⟩

theorem matrix_step (ab : MatrixLow K m n) (az : MatrixLow K m 1) :
    MatrixLow K m (n+1) := by
  intro P _ f
  obtain ⟨u,hu⟩ := ab _ (FrozenZ f)
  obtain ⟨v,hv⟩ := az _ (FrozenB f)
  obtain ⟨w,hw⟩ := ab _ (RowDiff f)
  let d := u+v+w
  obtain ⟨T,h⟩ := rich_mixed (d+2)
  by_contra no
  obtain ⟨X,D,k,M,a,b,t⟩ := matrix_unbounded no (fun i j => T.bit i j = true)
  let F := ThreeBlocks D f M
  have g (i j) : F (a i) (fun r => b j r.succ) (b j 0) ↔ T.bit i j = true := by
    unfold F ThreeBlocks
    rw [show Fin.cons (b j 0) (fun r : Fin n => b j r.succ) = b j from by
      funext s; cases s using Fin.cases <;> rfl]
    exact t _ _
  obtain ⟨x,y,z,mix,diag⟩ := h _ _ _ F a (fun j r => b j r.succ) (fun j => b j 0) g
  have low (c) : ¬ Shreds (fun a b => F a b c) d := by
    rintro ⟨p,q,r⟩
    apply hu X D k (Names (fun _ => c) M)
    apply shrink_shreds (d := d) _ (by unfold d; omega)
    exact ⟨p,q,fun i j => (frozen_z D f M _ _ _).trans (r i j)⟩
  have low' (b) : ¬ Shreds (fun a c => F a b c) d := by
    rintro ⟨p,q,r⟩
    apply hv X D k (Names b M)
    apply shrink_shreds (d := d) _ (by unfold d; omega)
    exact ⟨p,fun j _ => q j,fun i j => (frozen_b D f M _ _ _).trans (r i j)⟩
  have bad := diagonal_matrix mix low low' diag
  unfold F at bad
  rw [← row_diff] at bad
  exact hw X D k _ (shrink_shreds bad (by unfold d; omega))

theorem matrix_blocks (single : MatrixLow K 1 1) (m n : ℕ) :
    MatrixLow K (m+1) (n+1) := by
  have left (t : ℕ) : MatrixLow K 1 (t+1) := by
    induction t with
    | zero => exact single
    | succ _ ih => exact matrix_step ih single
  induction n with
  | zero => exact matrix_flip (left m)
  | succ _ ih => exact matrix_step ih (matrix_flip (left m))

theorem matrix_all (single : MatrixLow K 1 1) (m n : ℕ) : MatrixLow K m n := by
  have empty (k : ℕ) : MatrixLow K 0 k := by
    intro P _ f
    refine ⟨1,?_⟩
    rintro _ _ _ _ ⟨a,b,t⟩
    have p := (t (fun _ => True) 0).mpr trivial
    rw [Subsingleton.elim (a fun _ => True) (a fun _ => False)] at p
    exact (t _ _).mp p
  cases m with
  | zero => exact empty _
  | succ m =>
    cases n with
    | zero => exact matrix_flip (empty _)
    | succ n => exact matrix_blocks single m n

theorem matrix_finite [Finite I] [Finite J] [Finite P] (single : MatrixLow K 1 1)
    (f : RealFO L P (I ⊕ J)) :
    ∃ d, ∀ X D, K X D → ∀ M, ¬ Shreds
      (fun (a : I → X) (b : J → X) => RealSat D f M (Sum.elim a b)) d := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  let e := Fintype.equivFin I
  let g := Fintype.equivFin J
  obtain ⟨d,h⟩ := matrix_all single _ _ P (.subst id (Sum.map e g) f)
  refine ⟨d,?_⟩
  rintro X D k M ⟨a,b,t⟩
  apply h X D k M
  refine ⟨fun i => a i ∘ e.symm,fun j => b j ∘ g.symm,fun i j => ?_⟩
  have eq : Sum.elim (a i ∘ e.symm) (b j ∘ g.symm) ∘ Sum.map e g = Sum.elim (a i) (b j) := by
    funext u; cases u <;> simp
  unfold Evaluate
  rw [RealSat,eq,comp_id]
  exact t i j

end SparseFO
