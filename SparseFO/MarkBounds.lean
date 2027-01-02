module
public import SparseFO.MarkLayout
public import SparseFO.OrderedDepth

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

/-- l centers have already been used. The remaining height h is only
a bound in the proof and is never read by the array evaluator. -/
structure MarkBoard (Q l h : ℕ) where
  n : ℕ
  E : Fin n → Fin n → Prop
  simple : Simple E
  S : Finset (Fin n)
  path : PrefixRun E (3*Radius Q) l S
  depth : orderedDepth simple path ≤ h
  W : ℕ → ℕ
  tree : OrderedTree simple (Radius Q) path W

variable {P I : Type} {Q l h : ℕ}

def painted (b : MarkBoard Q l h) (A : P → Fin b.n → Prop) : Canvas P :=
  ⟨Fin b.n,b.E,b.simple,(· ∈ b.S),A⟩

def readsOn (b : MarkBoard Q l h) (a : MarkInput b.n P) (A : P → Fin b.n → Prop) :=
  ∀ j x, x ∈ b.S → (a j x = true ↔ A j x)

def DeliversMark (b : MarkBoard Q l h) (p : MarkProgram b.n Q P) (u : Bool) (F : Ink P) :=
  FitsRows p b.S u ∧
  ∀ (a : MarkInput b.n P) (A : P → Fin b.n → Prop), readsOn b a A →
    ∀ x : Fin b.n, (u = true → x ∈ b.S) → (runMarks p a x = true ↔ F (painted b A) x)

def ScanBound (Q l h : ℕ) (u : Bool) (F : Ink P) (c : ℕ) :=
  ∀ b : MarkBoard Q l h, ∃ p : MarkProgram b.n Q P,
    DeliversMark b p u F ∧ arrayWork p b.S.card ≤ c*(b.W 0+1)

def Scannable (Q l h : ℕ) (u : Bool) (F : Ink P) := ∃ c, ScanBound Q l h u F c

theorem board_size (b : MarkBoard Q l h) : b.S.card ≤ b.W 0 := by
  obtain ⟨n,E,s,S,path,_,W,t⟩ := b
  change S.card ≤ W 0
  cases t with
  | empty => simp
  | fork => simp [LevelVolume]

variable {u : Bool} {F G : Ink P}

theorem scan_congr (v : Scannable Q l h u F)
    (e : ∀ (A : Canvas P) x, F A x ↔ G A x) : Scannable Q l h u G := by
  rw [show G = F from funext fun A => funext fun x => propext (e A x).symm]
  exact v

theorem scan_given (a : InputInk P F) : Scannable Q l h true F := by
  obtain ⟨i,rfl⟩ := a
  exact ⟨1,fun b => ⟨.read i,⟨.read _ _,fun _ _ t x m => t i x (m rfl)⟩,
    by rw [arrayWork,one_mul]; exact Nat.succ_le_succ (board_size b)⟩⟩

theorem scan_combine [Finite I] (g : I → Ink P) (v : ∀ i, Scannable Q l h u (g i))
    (f : (I → Prop) → Prop) :
    Scannable Q l h u (fun A x => f (fun i => g i A x)) := by
  let _ := Fintype.ofFinite I
  unfold Scannable ScanBound at v
  choose c hc using v
  refine ⟨Fintype.card I+Fintype.card (I → Bool)+∑ i, c i,fun b => ?_⟩
  choose p hp t using fun i => hc i b
  let tab : (I → Bool) → Bool := fun a => decide (f (fun i => a i = true))
  refine ⟨.combine p tab,⟨.combine _ (fun i => (hp i).1),?_⟩,?_⟩
  · intro a A ok x m
    rw [runMarks]
    dsimp only [tab]
    rw [decide_eq_true_eq]
    exact iff_of_eq (congrArg f (funext fun i => propext ((hp i).2 a A ok x m)))
  rw [arrayWork,add_mul _ _ (b.W 0+1),sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ (board_size b)))
    (sum_le_sum fun i _ => t i)

theorem scan_binary (v : Scannable Q l h u F) (w : Scannable Q l h u G) (f : Prop → Prop → Prop) :
    Scannable Q l h u (fun A x => f (F A x) (G A x)) := by
  let g : Bool → Ink P := fun i => if i then F else G
  have y : ∀ i, Scannable Q l h u (g i) := by intro i; cases i <;> [exact w; exact v]
  exact scan_combine g y (fun p => f (p true) (p false))

theorem scan_nonempty (v : Scannable Q l h true F) (u : Bool) :
    Scannable Q l h u (fun A _ => ∃ y, A.live y ∧ F A y) := by
  obtain ⟨c,p⟩ := v
  refine ⟨2+c,fun b => ?_⟩
  obtain ⟨s,e,t⟩ := p b
  refine ⟨.any b.S s,⟨.any _ e.1,?_⟩,?_⟩
  · intro a A ok _ _
    rw [runMarks,decide_eq_true_eq]
    exact exists_congr fun x => and_congr_right fun m => e.2 a A ok x (fun _ => m)
  rw [arrayWork,add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ (board_size b))) t

end
end SparseFO
