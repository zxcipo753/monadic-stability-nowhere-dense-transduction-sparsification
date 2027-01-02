module
public import SparseFO.BlockPiercing

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {P : BoxTest} {b n t : ℕ}

def RepairPrice (b t : ℕ) := ExtraCost b t * (b*b) + ExtraCost b t * (b*b)

theorem lift_pins (p : 0 < b) (w : Widens P) (f : AvoidBoxes t P)
    {s : Pins} (h : PinsCover (Batch b P) n s) :
    ∃ a : Pins, a.card ≤ s.card * (t*(t+2)) + n * RepairPrice b t ∧ PinsCover P (b*n) a := by
  choose R hr using fun i => congestion_cuts p f i n
  choose C hc using fun j => congestion_cuts p (across_boxes f) j n
  choose A ha using fun i => left_offsets w (hr i).2
  choose B hb using fun j => right_offsets (hc j).2
  let G := fun z : ℕ × ℕ => InBlock b z.1 z.2 (A z.1 z.2) (insert 0 (insert (b-1) (B z.2 z.1)))
  have g (z) : (G z).card ≤ t*(t+2) := by
    apply (pin_budget _ _ _ _ _).trans
    apply Nat.mul_le_mul (ha _ _).1
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ (hb _ _).1)))
  refine ⟨s.biUnion G ∪ (Repairs b n R false ∪ Repairs b n C true),?_,?_⟩
  · unfold RepairPrice
    rw [Nat.mul_add n]
    exact (card_union_le _ _).trans (Nat.add_le_add (union_budget g)
      ((card_union_le _ _).trans (Nat.add_le_add (repairs_card _ _ _ (fun i => (hr i).1))
        (repairs_card _ _ _ (fun j => (hc j).1)))))
  intro a x y an xy yn q
  let i := a/b
  let l := a%b
  have lt : l < b := Nat.mod_lt _ p
  have eq : a = b*i+l := (Nat.div_add_mod a b).symm
  have il : i < n := batch_index p an
  rw [eq] at q ⊢
  have d := batch_index p yn
  by_cases cl : CleanSpan (R i) (x/b) (y/b)
  · obtain ⟨j,m,u,v⟩ := coarse_pin p w h lt il xy yn q
    by_cases e : i ∈ C j
    · obtain ⟨z,o,r⟩ := repair_hit (i := i) p lt xy u v
      exact ⟨z,mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
        ⟨j,mem_range.mpr (v.trans_lt d),mem_biUnion.mpr ⟨i,e,o⟩⟩)),r⟩
    have left := (ha i j).2 _ _ _ u v d cl lt
      (w _ _ _ _ _ _ _ _ le_rfl le_rfl (batch_bounds p x).1 (batch_bounds p y).2 q)
    obtain ⟨z,r,tz⟩ := batch_hit p w lt xy u v q (fun a c => (hb j i).2 a c il e)
    exact ⟨_,mem_union_left _ (mem_biUnion.mpr ⟨(i,j),m,in_block left r⟩),tz⟩
  unfold CleanSpan at cl
  push Not at cl
  obtain ⟨j,m,u,v,_⟩ := cl
  obtain ⟨z,o,r⟩ := repair_hit (i := i) p lt xy u v
  exact ⟨z,mem_union_right _ (mem_union_left _ (mem_biUnion.mpr
    ⟨i,mem_range.mpr il,mem_biUnion.mpr ⟨j,m,o⟩⟩)),r⟩

def BatchSize (t : ℕ) := t*(t+2)+2
def PinFactor (t : ℕ) := RepairPrice (BatchSize t) t + 1
def LinearFactor (t : ℕ) := BatchSize t * PinFactor t

theorem pins_power (k : ℕ) (w : Widens P) (f : AvoidBoxes t P) :
    ∃ s : Pins, s.card ≤ BatchSize t ^ k * PinFactor t ∧ PinsCover P (BatchSize t ^ k) s := by
  induction k generalizing P with
  | zero =>
    refine ⟨{(0,0)},by simp [PinFactor],?_⟩
    intro i x y a d e _
    simp only [pow_zero] at a e
    exact ⟨0,by simp [show i = 0 by omega],by omega,by omega⟩
  | succ k ih =>
    have pos : 0 < BatchSize t := by unfold BatchSize; omega
    obtain ⟨s,c,h⟩ := ih (batch_widens w _) (batch_boxes pos f)
    obtain ⟨a,m,g⟩ := lift_pins pos w f h
    rw [pow_succ']
    refine ⟨a,m.trans ((Nat.add_le_add (Nat.mul_le_mul_right _ c) le_rfl).trans ?_),g⟩
    rw [Nat.mul_assoc,← Nat.mul_add,mul_comm (BatchSize t),Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [show BatchSize t = t*(t+2)+2 from rfl,add_mul,mul_comm (PinFactor t)]
    unfold PinFactor BatchSize
    omega

theorem pad_power (b n : ℕ) (p : 2 ≤ b) (q : 0 < n) :
    ∃ k : ℕ, n ≤ b^k ∧ b^k ≤ n*b := by
  have large (k : ℕ) : k+1 ≤ b^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have := Nat.mul_le_mul ih p
      omega
  have h : ∃ k : ℕ, n ≤ b^k := ⟨n,by have := large n; omega⟩
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  cases e : Nat.find h with
  | zero =>
    rw [pow_zero]
    exact Nat.mul_pos q (by omega)
  | succ k =>
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (le_of_not_ge (Nat.find_min h (by omega : k < Nat.find h)))

/-- A linear number of row and column pairs suffices to hit every
witness, including witnesses spanning several consecutive columns. -/
theorem linear_pins (w : Widens P) (f : AvoidBoxes t P) (n : ℕ) :
    ∃ s : Pins, s.card ≤ n * LinearFactor t ∧ PinsCover P n s := by
  by_cases q : 0 < n
  · obtain ⟨k,a,c⟩ := pad_power (BatchSize t) n (by unfold BatchSize; omega) q
    obtain ⟨s,m,g⟩ := pins_power k w f
    exact ⟨s,m.trans (by unfold LinearFactor; rw [← mul_assoc]; exact Nat.mul_le_mul_right _ c),
      fun i x y p d e => g i x y (p.trans_le a) d (e.trans_le a)⟩
  exact ⟨∅,by simp,fun _ _ _ h => (q (Nat.zero_lt_of_lt h)).elim⟩

end
end SparseFO
