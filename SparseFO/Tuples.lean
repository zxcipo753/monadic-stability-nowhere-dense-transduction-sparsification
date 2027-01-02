module
public import SparseFO.RealLogic
public import SparseFO.Uniform
public import Mathlib.Basic.Finite.Sum

@[expose] public section
namespace SparseFO

variable {L : ℕ → Type} {P X I : Type} {m n : ℕ} {K : Structures L}

def FrozenA (f : BlockFO L P m (n+1)) : BlockFO L (Fin m ⊕ P) n 1 :=
  NameInputs f (Sum.elim Sum.inl (Fin.cases (.inr (.inr 0)) fun j => .inr (.inl j)))

def FrozenB (f : BlockFO L P m (n+1)) : BlockFO L (Fin n ⊕ P) m 1 :=
  NameInputs f (Sum.elim (fun i => .inr (.inl i)) (Fin.cases (.inr (.inr 0)) Sum.inl))

def FrozenZ (f : BlockFO L P m (n+1)) : BlockFO L (Unit ⊕ P) m n :=
  NameInputs f (SplitLast m n)

theorem frozen_a (D : StructureOn L X) (f : BlockFO L P m (n+1)) (M : P → Finset X)
    (a : Fin m → X) (b : Fin n → X) (z : X) :
    Evaluate D (FrozenA f) (Names a M) b (fun _ => z) ↔ ThreeBlocks D f M a b z := by
  unfold Evaluate FrozenA ThreeBlocks
  rw [names_correct]
  unfold Evaluate
  apply iff_of_eq
  congr 1
  funext i
  rcases i with i|j
  · rfl
  cases j using Fin.cases <;> rfl

theorem frozen_b (D : StructureOn L X) (f : BlockFO L P m (n+1)) (M : P → Finset X)
    (a : Fin m → X) (b : Fin n → X) (z : X) :
    Evaluate D (FrozenB f) (Names b M) a (fun _ => z) ↔ ThreeBlocks D f M a b z := by
  unfold Evaluate FrozenB ThreeBlocks
  rw [names_correct]
  unfold Evaluate
  apply iff_of_eq
  congr 1
  funext i
  rcases i with i|j
  · rfl
  cases j using Fin.cases <;> rfl

theorem frozen_z (D : StructureOn L X) (f : BlockFO L P m (n+1)) (M : P → Finset X)
    (a : Fin m → X) (b : Fin n → X) (z : X) :
    Evaluate D (FrozenZ f) (Names (fun _ => z) M) a b ↔ ThreeBlocks D f M a b z := by
  unfold Evaluate FrozenZ ThreeBlocks
  rw [names_correct]
  unfold Evaluate
  apply iff_of_eq
  congr 1
  funext i
  rcases i with i|j
  · rfl
  cases j using Fin.cases <;> rfl

theorem add_coordinate (ab : Controlled K m n) (az : Controlled K m 1)
    (bz : Controlled K n 1) : Controlled K m (n+1) := by
  intro P _ f
  obtain ⟨u,hu⟩ := bz _ (FrozenA f)
  obtain ⟨v,hv⟩ := az _ (FrozenB f)
  obtain ⟨w,hw⟩ := ab _ (FrozenZ f)
  obtain ⟨s,hs⟩ := ab _ (Shorten f True)
  obtain ⟨t,ht⟩ := ab _ (Shorten f False)
  let l := u + v + w + s + t
  obtain ⟨N,reduce⟩ := slice_bound l
  refine ⟨N,?_⟩
  rintro X D hD M ⟨a,b,lad⟩
  have lo : LowSlices (ThreeBlocks D f M) l := by
    refine ⟨?_,?_,?_⟩
    · rintro x ⟨y,z,h⟩
      exact bound_lift hu (show u ≤ l by unfold l; omega) hD (Names x M)
        ⟨y,fun j _ => z j,fun i j => (frozen_a D f M x (y i) (z j)).trans (h i j)⟩
    · rintro y ⟨x,z,h⟩
      exact bound_lift hv (show v ≤ l by unfold l; omega) hD (Names y M)
        ⟨x,fun j _ => z j,fun i j => (frozen_b D f M (x i) y (z j)).trans (h i j)⟩
    · rintro z ⟨x,y,h⟩
      exact bound_lift hw (show w ≤ l by unfold l; omega) hD (Names (fun _ => z) M)
        ⟨x,y,fun i j => (frozen_z D f M (x i) (y j) z).trans (h i j)⟩
  have short (S : Finset X) (e : Prop) : ¬ Ladder (MarkedSlice (ThreeBlocks D f M) S e) l := by
    rw [← shortened]
    by_cases he : e
    · rw [propext (iff_true_intro he)]
      exact bound_lift hs (show s ≤ l by unfold l; omega) hD _
    rw [propext (iff_false_intro he)]
    exact bound_lift ht (show t ≤ l by unfold l; omega) hD _
  apply reduce _ _ _ _ lo short
  refine ⟨a,fun j => (fun i => b j i.succ,b j 0),fun i j => ?_⟩
  have eq : Fin.cons (b j 0) (fun i : Fin n => b j i.succ) = b j := by
    funext i
    cases i using Fin.cases <;> rfl
  change Evaluate D f M (a i) (Fin.cons (b j 0) (fun i : Fin n => b j i.succ)) ↔ i ≤ j
  rw [eq]
  exact lad i j

theorem control_blocks (singles : SingletonBounds K) (m n : ℕ) : Controlled K (m+1) (n+1) := by
  have left (k : ℕ) : Controlled K 1 (k+1) := by
    induction k with
    | zero => exact singles
    | succ k ih => exact add_coordinate ih singles (flip_control ih)
  induction n with
  | zero => exact flip_control (left m)
  | succ n ih => exact add_coordinate ih (flip_control (left m)) (flip_control (left n))

def ParamTest (D : StructureOn L X) (f : RealFO L P (I ⊕ (Fin m ⊕ Fin n)))
    (M : P → Finset X) (t : I → X) (a : Fin m → X) (b : Fin n → X) :=
  RealSat D f M (Sum.elim t (Sum.elim a b))

/-- A common bound over all structures, finite marks and parameter values. -/
theorem tuple_stability [Finite P] [Finite I] (singles : SingletonBounds K)
    (f : RealFO L P (I ⊕ (Fin (m+1) ⊕ Fin (n+1)))) :
    ∃ N, ∀ X D, K X D → ∀ M t, ¬ Ladder (ParamTest D f M t) N := by
  obtain ⟨N,h⟩ := control_blocks singles m n _ (NameInputs f id)
  refine ⟨N,?_⟩
  rintro X D hD M t ⟨a,b,lad⟩
  apply h X D hD (Names t M)
  refine ⟨a,b,fun i j => ?_⟩
  unfold Evaluate
  rw [names_correct]
  exact lad i j

end SparseFO
