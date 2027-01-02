module
public import SparseFO.PoolOrders

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable (O : ∀ o, X o → X o → Prop)

variable [∀ k, Countable (L k)] [∀ o, Nonempty (X o)]
    (A : ∀ o, StructureOn L (X o)) (j : ℕ → PoolJob)
    (low : MatrixLow (RealFamily (fun o => LineData (A o) (O o))) 1 1)
include low

theorem joint_invariant (n : ℕ) : Ready (JointPool O (HistoryAt A j n)) n ∧
    MatrixLow (RealFamily (JointPool O (HistoryAt A j n))) 1 1 := by
  induction n with
  | zero =>
    rw [HistoryAt,joint_base]
    exact ⟨base_ready _,pool_matrices _ low⟩
  | succ n ih =>
    rw [HistoryAt]
    rcases joint_step O (j n) ih.1 with e|⟨B,h,G,e,u⟩ <;> rw [e]
    · exact ⟨ready_skip ih.1,ih.2⟩
    refine ⟨pool_ready _ ih.1,?_⟩
    apply layer_omission _ (pool_language G ih.1) (fun _ => .inr (PoolOrigin _)) _ u ih.2
    refine ⟨.atom (k := 1) (.inr (.inl (true,0))) (fun _ => ()),fun o v => ?_⟩
    dsimp only
    rw [pool_inc G o (show LevelAt (.inr (PoolOrigin (X o))) ≤ n from Nat.zero_le _)]
    exact (pool_ready G ih.1).anchor o (v ())

theorem joint_omission : MatrixLow (RealFamily (JointPool O (WholePool A j))) 1 1 := by
  intro P _ p
  obtain ⟨n,h⟩ := (only_below p).exists
  obtain ⟨m,t⟩ := (joint_invariant O A j low n).2 P p
  refine ⟨m,?_⟩
  rintro _ _ ⟨o,e⟩ M ⟨a,b,f⟩
  cases e
  apply t _ _ (family_mem _ o) M
  refine ⟨a,b,fun i l => ?_⟩
  apply Iff.trans _ (f i l)
  apply Iff.symm
  apply h
  rintro k ((_ | _)|r) g
  · exact whole_agree A j (.inl _) (by simp [KeyOf]) o
  · exact fun _ => Iff.rfl
  cases r <;> exact whole_agree A j (n := n) (.inr _) g o

end
end SparseFO
