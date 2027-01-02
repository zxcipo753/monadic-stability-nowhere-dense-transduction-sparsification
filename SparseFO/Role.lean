module
public import SparseFO.Promotion
public import SparseFO.Descent

public section
namespace SparseFO

variable {I : Type} {X : I → Type} [DecidableEq I] {k L d : ℕ}
variable {W : Type}

/-- Test tuples carry presentations for the promoted test roles and ordinary
values for the rest. Unused slots are ignored by evaluation. -/
structure Tests (R : Matrix X) (k L : ℕ) (s : List I) where
  p : Lists X k
  x : (i : I) → X i
  valid : ∀ j ∈ s, Valid L R j (p j)

def Stage (R : Matrix X) (k L : ℕ) (s : List I) (F : W → Matrix X) (w : W)
    (z : Tests R k L s) := Eval (F w) z.p s z.x

theorem valid_on (big : 2 * (L^2 + L) < k) {R : Matrix X} {p : Lists X k}
    {i : I} (s : List I) (nd : s.Nodup) (fresh : i ∉ s)
    (valid : ∀ j ∈ i::s, Valid L R j (p j)) :
    Valid L (Eval R p s) i (p i) := by
  induction s generalizing i with
  | nil => exact valid i (by simp)
  | cons a s ih =>
    obtain ⟨na,ns⟩ := List.nodup_cons.mp nd
    have pair := not_or.mp (mt List.mem_cons.mpr fresh)
    exact (interchange big pair.1 (ih ns pair.2 fun j h => valid j (List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (List.mem_cons_of_mem _))))
      (ih ns na fun j h => valid j (List.mem_cons_of_mem _ h))).1

theorem stage_original (big : 2 * (L^2 + L) < k) (room : 2^d * L < k)
    (R : Matrix X) (F : W → Matrix X) (s : List I) (nd : s.Nodup)
    (valid : ∀ w j, j ∈ s → ∀ a : Fin k → X j, Valid L R j a → Valid L (F w) j a)
    {S : W → Prop} (tree : Tree (Stage R k L s F) d S) : Tree F d S := by
  induction s with
  | nil =>
    clear nd valid
    induction d generalizing S with
    | zero => exact tree
    | succ d ih =>
      obtain ⟨z,l,r⟩ := tree
      have h : 2^d*L < k :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) room
      exact ⟨z.x,ih h l,ih h r⟩
  | cons i s ih =>
    obtain ⟨fresh,ns⟩ := List.nodup_cons.mp nd
    apply ih ns (fun w j h => valid w j (List.mem_cons_of_mem _ h))
    refine original_tests (k := k) (L := L) ?_ room tree
    intro z
    let t := fun a : Fin k => (⟨z.p,Function.update z.x i (z.p i a),
      fun j h => z.valid j (List.mem_cons_of_mem _ h)⟩ : Tests R k L s)
    refine ⟨t,fun w => ?_⟩
    have h := valid_on (R := F w) (p := z.p) big s ns fresh
      (fun j hj => valid w j hj _ (z.valid j hj))
    exact h z.x

def ObjectRow (R : Matrix X) (i : I) (w : X i) : Matrix X :=
  fun x => R (Function.update x i w)

abbrev Presentation (R : Matrix X) (i : I) (k L : ℕ) :=
  {a : Fin k → X i // Function.Injective a ∧ Valid L R i a}

/-- S5.3 in one orientation. The tests may vary their presentations from node
to node, and rows may include duplicate presentations of one profile. -/
theorem role_rank (R : Matrix X) (i : I) (s : List I) (nd : s.Nodup) (fresh : i ∉ s)
    (d k L : ℕ) (lpos : 1 ≤ L) (big : 2*(L^2+L) < k) (room : 2^(d+1)*L < k)
    (sep : Function.Injective (ObjectRow R i))
    (bound : ¬ Tree (ObjectRow R i) (d+1) (fun _ => True)) :
    (¬ Tree (Stage R k L s (ObjectRow R i)) (d+1) (fun _ => True)) ∧
    (¬ Tree (Stage R k L s (fun a : Presentation R i k L => Promote R i a.val))
      d (fun _ => True)) := by
  have ne (j) (h : j ∈ s) : j ≠ i := fun e => fresh (e ▸ h)
  constructor
  · intro t
    apply bound
    refine stage_original big room R _ s nd ?_ t
    intro w j hj a ha x
    unfold Line ObjectRow
    simp only [Function.update_comm (ne j hj)]
    exact ha _
  intro t
  have lt : 2^d * L < k :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) room
  have step := stage_original big lt R
    (fun a : Presentation R i k L => Promote R i a.val) s nd
    (fun a j hj _ h => (interchange big (ne j hj) h a.property.2).1) t
  have enough : d*L+1 < k := by
    have h : d+1 ≤ 2^d := Nat.lt_two_pow_self
    have m := Nat.mul_le_mul_right L h
    rw [Nat.succ_mul] at m
    omega
  exact promoted_rank sep (fun a : Presentation R i k L => a.val)
    (fun a => a.property.1) (fun a z => a.property.2 z) enough bound step

theorem total_drop [Fintype I] (r : I → ℕ) (pos : ∀ i, 1 ≤ r i)
    (s : Finset I) (h : s.Nonempty) :
    (∑ i, (r i - if i ∈ s then 1 else 0)) < ∑ i, r i := by
  obtain ⟨i,hi⟩ := h
  exact Finset.sum_lt_sum (fun _ _ => Nat.sub_le _ _)
    ⟨i,Finset.mem_univ _,by simp [hi]; have := pos i; omega⟩

end SparseFO
