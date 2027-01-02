module
public import SparseFO.WindowPacking

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

abbrev BoxTest := ℕ → ℕ → ℕ → ℕ → Prop

def Widens (P : BoxTest) := ∀ a b c d x y z w,
  x ≤ a → b ≤ y → z ≤ c → d ≤ w → P a b c d → P x y z w

def AvoidBoxes (t : ℕ) (P : BoxTest) :=
  ∀ {m n} (u : Windows m t) (v : Windows n t), Spaced u → Spaced v →
    (∀ i j, P (u i).1.val (u i).2.val (v j).1.val (v j).2.val) → False

def AcrossBoxes (P : BoxTest) : BoxTest := fun a b c d => P c d a b
def Tip (b i : ℕ) := b*i + (b-1)
def Batch (b : ℕ) (P : BoxTest) : BoxTest := fun a d x y => P (b*a) (Tip b d) (b*x) (Tip b y)

variable {t b n m : ℕ} {P : BoxTest}

theorem across_boxes (h : AvoidBoxes t P) : AvoidBoxes t (AcrossBoxes P) :=
  fun u v p q g => h v u q p (fun i j => g j i)

theorem tip_next (p : 0 < b) (i : ℕ) : Tip b i + 1 = b*(i+1) := by
  rw [Nat.mul_succ]; unfold Tip; omega

theorem tip_lt (p : 0 < b) {i j : ℕ} (q : i < j) : Tip b i < b*j := by
  have := Nat.mul_le_mul_left b q
  change b*(i+1) ≤ b*j at this
  rwa [← tip_next p] at this

theorem tip_mono (b : ℕ) {i j : ℕ} (q : i ≤ j) : Tip b i ≤ Tip b j :=
  Nat.add_le_add_right (Nat.mul_le_mul_left b q) _

theorem batch_widens (h : Widens P) (b : ℕ) : Widens (Batch b P) := by
  intro a d x y i j k l e f g u
  exact h _ _ _ _ _ _ _ _ (Nat.mul_le_mul_left b e) (tip_mono b f)
    (Nat.mul_le_mul_left b g) (tip_mono b u)

def BatchWindow (p : 0 < b) (u : Windows n t) : Windows (b*n) t :=
  fun i => (⟨b*(u i).1.val,lt_of_le_of_lt (Nat.le_add_right _ _) (tip_lt p (u i).1.isLt)⟩,
    ⟨Tip b (u i).2.val,tip_lt p (u i).2.isLt⟩)

theorem batch_spaced (p : 0 < b) {u : Windows n t} (q : Spaced u) :
    Spaced (BatchWindow p u) :=
  ⟨fun i => le_trans (Nat.mul_le_mul_left b (q.1 i)) (Nat.le_add_right _ _),
    fun i j e => tip_lt p (q.2 i j e)⟩

theorem batch_boxes (p : 0 < b) (h : AvoidBoxes t P) : AvoidBoxes t (Batch b P) :=
  fun _ _ q r e => h _ _ (batch_spaced p q) (batch_spaced p r) e

def ShiftWindow (z : ℕ) (u : Windows b t) : Windows (z+b) t :=
  fun i => (⟨z+(u i).1.val,Nat.add_lt_add_left (u i).1.isLt _⟩,
            ⟨z+(u i).2.val,Nat.add_lt_add_left (u i).2.isLt _⟩)

theorem shift_spaced (z : ℕ) {u : Windows b t} (q : Spaced u) :
    Spaced (ShiftWindow z u) :=
  ⟨fun i => Nat.add_le_add_left (q.1 i) _,fun i j e => Nat.add_lt_add_left (q.2 i j e) _⟩

def Congested (P : BoxTest) (b t i x y : ℕ) :=
  ∃ u : Windows b t, Spaced u ∧ ∀ k,
    P (b*i+(u k).1.val) (b*i+(u k).2.val) (b*x) (Tip b y)

def ExtraCost (b t : ℕ) := Fintype.card (Windows b t) * t

/-- For one batch on the first axis, a bounded number of cuts on the
other axis meets every interval supporting t disjoint witnesses in the batch. -/
theorem congestion_cuts (p : 0 < b) (h : AvoidBoxes t P) (i n : ℕ) :
    ∃ s : Finset ℕ, s.card ≤ ExtraCost b t ∧ Pierces n (Congested P b t i) s := by
  let Q := fun (u : Windows b t) (x y : ℕ) => Spaced u ∧ ∀ k,
    P (b*i+(u k).1.val) (b*i+(u k).2.val) (b*x) (Tip b y)
  have each (u : Windows b t) : ∃ s : Finset ℕ, s.card ≤ t ∧ Pierces n (Q u) s := by
    by_cases a : Spaced u
    · apply pierce_windows (t := t)
      exact fun v g z => h _ _ (shift_spaced (b*i) a) (batch_spaced p g) (fun k j => (z j).2 k)
    exact ⟨∅,by simp,fun _ _ _ _ e => (a e.1).elim⟩
  choose s hs using each
  refine ⟨univ.biUnion s,?_,?_⟩
  · simpa [ExtraCost] using union_budget (s := univ) (fun u => (hs u).1)
  rintro x y d e ⟨u,g,z⟩
  obtain ⟨w,l,r⟩ := (hs u).2 x y d e ⟨g,z⟩
  exact ⟨w,mem_biUnion.mpr ⟨u,mem_univ _,l⟩,r⟩

end
end SparseFO
