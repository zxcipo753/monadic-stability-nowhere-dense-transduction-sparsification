module
public import SparseFO.RankedCost

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
structure RankBoard (Q l h : ℕ) where
  n : ℕ
  E : Fin n → Fin n → Prop
  simple : Simple E
  S : Finset (Fin n)
  path : PrefixRun E (3*Radius Q) l S
  depth : rankDepth simple path ≤ h
  W : ℕ → ℕ
  tree : RankedTree simple (Radius Q) path W

variable {P I : Type} {Q l h : ℕ}

def rankPaint (b : RankBoard Q l h) (A : P → Fin b.n → Prop) : Canvas P :=
  ⟨Fin b.n,b.E,b.simple,(· ∈ b.S),A⟩

def rankReads (b : RankBoard Q l h) (a : MarkInput b.n P) (A : P → Fin b.n → Prop) :=
  ∀ j x, x ∈ b.S → (a j x = true ↔ A j x)

def RankOutput (b : RankBoard Q l h) (p : MarkProgram b.n Q P) (u : Bool) (F : Ink P) :=
  FitsRows p b.S u ∧
  ∀ (a : MarkInput b.n P) (A : P → Fin b.n → Prop), rankReads b a A →
    ∀ x : Fin b.n, (u = true → x ∈ b.S) → (runMarks p a x = true ↔ F (rankPaint b A) x)

theorem rank_board (b : RankBoard Q l h) : b.S.card ≤ b.W 0 := by
  obtain ⟨n,E,s,S,path,_,W,t⟩ := b
  change S.card ≤ W 0
  cases t with
  | empty => simp
  | fork => simp [LevelVolume]

variable {J : Type} {f : J → Ink P} {F : GTest P} {k i : ℕ} {u : Bool}

def RankBank (A : QueryBank f F Q k i) (b : RankBoard Q l h) (p : ChildPrograms b.n Q k J) :=
  ∀ z r, RankOutput b (p z r) z.isNone (fun G x => Full (A.ask z r) G (fun _ => x))

def rankBoard {n : ℕ} {E : Fin n → Fin n → Prop} (s : Simple E) (Q : ℕ) :
    RankBoard Q 0 (rankDepth s (FreshRun E (3*Radius Q) univ)) :=
  ⟨n,E,s,univ,_,le_rfl,_,rank_volume s _ n (by simp)⟩

def RankTracks (F : GTest P) (u : Bool) (g : Installed P Q) (c : ℕ → ℕ) :=
  ∀ n (E : Fin n → Fin n → Prop) (s : Simple E),
    let H := FreshRun E (3*Radius Q) univ
    let d := rankDepth s H
    let W := rankVolume s (Radius Q) n H
    FitsRows (g n E s) univ u ∧ ExactAnswers s univ u F (g n E s) ∧
      arrayWork (g n E s) n ≤ c d*(W 0+1)

variable {K : ∀ X : Type, (X → X → Prop) → Prop}

theorem rank_work {g : Installed P Q} {c : ℕ → ℕ} (t : RankTracks F u g c)
    (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
      (arrayWork (g n E s) n:ℝ) ≤ C*((n:ℝ)+1)^(1+ε) := by
  obtain ⟨h,stop⟩ := bounded_deletions nd (3*Radius Q)
  obtain ⟨D,d,vol⟩ := recursive_sizes nd (Radius Q) pos
  let B := ∑ j ∈ range (h+1), c j
  refine ⟨B*(D+1),by positivity,?_⟩
  intro n E mem s
  let H := FreshRun E (3*Radius Q) univ
  let W := rankVolume s (Radius Q) n H
  have z : rankDepth s H ≤ h := rank_limit s H (fun j v => by
    simpa using (stop _ E mem s j v).le)
  have r : c (rankDepth s H) ≤ B := single_le_sum (f := c)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le z))
  have a := (vol _ E mem s).2 W (rank_size (rank_volume s H n (by simp))) 0
  rw [Fintype.card_fin,Nat.cast_zero,zero_add] at a
  have k : arrayWork (g n E s) n ≤ B*(W 0+1) :=
    (t n E s).2.2.trans (Nat.mul_le_mul_right _ r)
  have b : (arrayWork (g n E s) n:ℝ) ≤ B*((W 0:ℝ)+1) := by exact_mod_cast k
  apply b.trans
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add a
    (Real.one_le_rpow (by simp) (by positivity))) (Nat.cast_nonneg _)

end
end SparseFO
