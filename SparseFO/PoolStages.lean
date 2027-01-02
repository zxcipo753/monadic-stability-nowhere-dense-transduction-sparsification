module
public import SparseFO.PoolJobs

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable [∀ k, Countable (L k)]

def PoolStep (j : PoolJob) (n : ℕ) (D : PoolData L X) : PoolData L X :=
  match j with
  | .inl (k,t,i,l) =>
    if h : ListReady D n t (MenuAt _ (Fin k) i) (MenuAt _ _ l) then AddPool (ListLayer h) else D
  | .inr (s,i) =>
    if h : PairReady D n s (MenuAt _ _ i) then AddPool (PairLayer h) else D

def HistoryAt (A : ∀ o, StructureOn L (X o)) (j : ℕ → PoolJob) : ℕ → PoolData L X
  | 0 => BaseData A
  | n+1 => PoolStep (j n) n (HistoryAt A j n)

def WholePool (A : ∀ o, StructureOn L (X o)) (j : ℕ → PoolJob) : PoolData L X :=
  fun o k r => HistoryAt A j ((KeyOf r).getD 0 + 1) o k r

omit [∀ k, Countable (L k)] in
theorem ready_skip (d : Ready D n) : Ready D (n+1) := by
  refine ⟨?_,fun k r i e t => d.vacant k r i e (by omega),d.anchor⟩
  intro k r
  obtain ⟨B,h,f,p,e,t,u⟩ := d.focus k r
  exact ⟨B,h,f,p,e,fun o v a i => Nat.le_succ_of_le (t o v a i),
    fun o E g => u o E (fun _ r h => g _ r (fun i l => Nat.lt_succ_of_lt (h i l)))⟩

theorem step_cases (j : PoolJob) (d : Ready D n) :
    PoolStep j n D = D ∨ ∃ (B : Type) (_ : Fintype B) (G : RawLayer D n B),
      PoolStep j n D = AddPool G ∧ LayerAllowed (PoolLayer G) := by
  rcases j with ⟨k,t,i,l⟩|⟨s,i⟩ <;> rw [PoolStep] <;> split
  · next h => exact Or.inr ⟨_,_,_,rfl,list_allowed d h⟩
  · exact Or.inl rfl
  · next h => exact Or.inr ⟨_,_,_,rfl,pair_allowed d h⟩
  exact Or.inl rfl

variable (A : ∀ o, StructureOn L (X o)) (j : ℕ → PoolJob)

theorem history_ready (n : ℕ) : Ready (HistoryAt A j n) n := by
  induction n with
  | zero => exact base_ready _
  | succ n ih =>
    rw [HistoryAt]
    rcases step_cases (j n) ih with e|⟨B,h,G,e,_⟩ <;> rw [e]
    · exact ready_skip ih
    exact pool_ready _ ih

theorem history_agree {k : ℕ} (r : PoolLang L k) (h : ∀ i, KeyOf r = some i → i < n)
    (le : n ≤ m) (o : Ω) (v) : HistoryAt A j m o k r v ↔ HistoryAt A j n o k r v := by
  induction m,le using Nat.le_induction with
  | base => rfl
  | succ m le ih =>
    rw [HistoryAt]
    rcases step_cases (j m) (history_ready A j m) with e|⟨B,hb,G,e,_⟩ <;> rw [e]
    · exact ih
    exact (pool_old G r (fun t => (h m t).not_ge le) o v).trans ih

theorem whole_agree {k : ℕ} (r : PoolLang L k) (h : ∀ i, KeyOf r = some i → i < n)
    (o : Ω) (v) : WholePool A j o k r v ↔ HistoryAt A j n o k r v := by
  have b : ∀ i, KeyOf r = some i → i < (KeyOf r).getD 0 + 1 := by
    intro i e; simp [e]
  rcases le_total n ((KeyOf r).getD 0 + 1) with g|g
  · exact history_agree A j r h g o v
  exact (history_agree A j r b g o v).symm

theorem pool_agree {P : Type} (p : RealFO (PoolLang L) P I) :
    ∀ᶠ n in atTop, ∀ o, RealSat (WholePool A j o) p = RealSat (HistoryAt A j n o) p := by
  filter_upwards [only_below p] with n h
  exact fun o => funext fun a => funext fun w =>
    propext (h _ _ _ (fun k r g => whole_agree A j r g o) a w)

theorem whole_graph (n : ℕ) (I : Type) [Fintype I] (o : Ω) (v) :
    Interp (WholePool A j o) (PoolGraph L n I) v ↔
    Interp (HistoryAt A j (n+1) o) (PoolGraph L n I) v :=
  whole_agree A j _ (by simp [KeyOf]) o _

end
end SparseFO
