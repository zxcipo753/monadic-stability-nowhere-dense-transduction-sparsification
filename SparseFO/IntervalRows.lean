module
public import SparseFO.IntervalProbe

@[expose] public section
open Function Finset
namespace SparseFO
variable {n : ℕ} {Y : Type} {T : RowTests n} {R : Fin n → Y → Prop}

/-- This test compares earlier witnesses with the fixed lower endpoint.
It does not compute the least representative of the guessed row. -/
def rowWindow (T : RowTests n) (p : Fin n → Bool) (l u : ℕ) : Bool :=
  (List.finRange n).any fun i => decide (l ≤ i.val) && decide (i.val < u) &&
    T.live i && p i && (List.finRange n).all fun j => !(decide (j.val < l) && T.same j i)

def RowInvariant (R : Fin n → Y → Prop) (p : Fin n → Bool) :=
  ∀ i j y, R i y → R j y → p i = p j

def rowHit (T : RowTests n) (p : Fin n → Bool) (i : ℕ) :=
  ∃ k : KeptRow T, k.val.val = i ∧ p k.val = true

theorem row_window (h : RowsCorrect T R) {p : Fin n → Bool} (ok : RowInvariant R p) :
    Occupied (rowHit T p) (rowWindow T p) := by
  intro l u
  simp only [rowWindow,List.any_eq_true,List.all_eq_true,List.mem_finRange,true_and,
    Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.and_eq_false_imp,forall_const]
  constructor
  · rintro ⟨i,⟨⟨⟨a,b⟩,live⟩,yes⟩,early⟩
    obtain ⟨y,t⟩ := (h.live i).mp live
    obtain ⟨k,rfl⟩ := (row_bijection h).2 y
    have low : l ≤ k.val.val := by
      by_contra! lt
      have same := (h.same k.val i).mpr ⟨_,row_value h k,t⟩
      exact Bool.false_ne_true ((early k.val lt).symm.trans same)
    exact ⟨_,low,lt_of_le_of_lt (row_minimal h k t) b,k,rfl,(ok _ _ _ (row_value h k) t).trans yes⟩
  rintro ⟨_,a,b,k,rfl,yes⟩
  obtain ⟨live,minimal⟩ := (first_row _ _).mp k.property
  refine ⟨k.val,⟨⟨⟨a,b⟩,live⟩,yes⟩,?_⟩
  intro j lt
  exact Bool.eq_false_iff.mpr (minimal j (Fin.mk_lt_mk.mpr (lt_of_lt_of_le lt a)))

def probeHeight (n : ℕ) := Nat.log 2 (n+1)+1

def discoverRows (T : RowTests n) (p : Fin n → Bool) :=
  probeTree (rowWindow T p) (probeHeight n) 0

theorem discover_rows (h : RowsCorrect T R) {p : Fin n → Bool} (ok : RowInvariant R p) :
    (∀ i, i ∈ (discoverRows T p).1 ↔ rowHit T p i) ∧
    (discoverRows T p).1.Pairwise (· < ·) ∧
    (discoverRows T p).2 ≤ 1+2*probeHeight n*(discoverRows T p).1.length := by
  have g := row_window h ok
  refine ⟨?_,probe_order g _ _,probe_calls g _ _⟩
  intro i
  rw [discoverRows,probe_mem g]
  refine ⟨fun a => a.2.2,fun a => ⟨Nat.zero_le _,?_,a⟩⟩
  obtain ⟨k,rfl,_⟩ := a
  rw [zero_add]
  exact k.val.isLt.trans (Nat.lt_succ_self n |>.trans
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)))

theorem discover_size (h : RowsCorrect T R) {p : Fin n → Bool} (ok : RowInvariant R p) :
    (discoverRows T p).1.length =
      (univ.filter (fun k : KeptRow T => p k.val = true)).card := by
  obtain ⟨mem,sorted,_⟩ := discover_rows h ok
  have nd := List.nodup_iff_pairwise_ne.mpr (sorted.imp fun a => ne_of_lt a)
  let f : KeptRow T → ℕ := fun k => k.val.val
  have inj : Injective f := fun _ _ e => Subtype.ext (Fin.ext e)
  rw [← List.toFinset_card_of_nodup nd,← card_image_of_injective _ inj]
  congr 1
  ext i
  simp only [List.mem_toFinset,mem,rowHit,mem_image,mem_filter,mem_univ,true_and,f]
  exact exists_congr fun _ => and_comm

end SparseFO
