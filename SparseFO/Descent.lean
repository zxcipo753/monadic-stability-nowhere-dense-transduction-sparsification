module
public import SparseFO.Vote
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section
open Finset
open scoped Classical
namespace SparseFO

variable {W Z Y P : Type} {k L d : ℕ}

/-- Keep at most one witness at each leaf. -/
theorem small_tree {D : W → Z → Prop} {S : W → Prop} (h : Tree D d S) :
    ∃ a : Finset W, a.card ≤ 2^d ∧ Tree D d (fun w => S w ∧ w ∈ a) := by
  classical
  induction d generalizing S with
  | zero =>
    obtain ⟨x,hx⟩ := h
    exact ⟨{x},by simp,x,hx,mem_singleton_self x⟩
  | succ d ih =>
    obtain ⟨z,l,r⟩ := h
    obtain ⟨a,ca,ta⟩ := ih l
    obtain ⟨b,cb,tb⟩ := ih r
    refine ⟨a ∪ b,?_,z,?_,?_⟩
    · rw [Nat.pow_succ]
      have := card_union_le a b
      omega
    · exact tree_mono ta fun _ g => ⟨⟨g.1.1,mem_union_left _ g.2⟩,g.1.2⟩
    · exact tree_mono tb fun _ g => ⟨⟨g.1.1,mem_union_right _ g.2⟩,g.1.2⟩

def TestList (D : W → Z → Prop) (E : W → Y → Prop) (k L : ℕ) :=
  ∀ y, ∃ l : Fin k → Z, ∀ w, (Errors (fun j => D w (l j)) (E w y)).card ≤ L

theorem sample_test {D : W → Z → Prop} {E : W → Y → Prop}
    (h : TestList D E k L) (a : Finset W) (size : a.card * L < k) (y : Y) :
    ∃ z, ∀ w ∈ a, D w z ↔ E w y := by
  classical
  obtain ⟨l,hg⟩ := h y
  let bad := fun w => Errors (fun j => D w (l j)) (E w y)
  have hsize : (a.biUnion bad).card < (univ : Finset (Fin k)).card := by
    rw [card_univ,Fintype.card_fin]
    apply lt_of_le_of_lt card_biUnion_le
    have bound : ∑ w ∈ a, (bad w).card ≤ ∑ _w ∈ a, L := sum_le_sum fun w _ => hg w
    exact lt_of_le_of_lt bound (by simpa using size)
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card hsize
  exact ⟨l j,fun w hw => Iff.of_eq (Classical.byContradiction fun e =>
    hj (mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨mem_univ _,e⟩⟩))⟩

/-- One promoted test coordinate can be removed at every internal node. -/
theorem original_tests {D : W → Z → Prop} {E : W → Y → Prop} {S : W → Prop}
    (h : TestList D E k L) (big : 2^d * L < k) (tree : Tree E d S) : Tree D d S := by
  induction d generalizing S with
  | zero => exact tree
  | succ d ih =>
    obtain ⟨a,ca,t⟩ := small_tree tree
    obtain ⟨y,l,r⟩ := t
    obtain ⟨z,hz⟩ := sample_test h a (lt_of_le_of_lt (Nat.mul_le_mul_right L ca) big) y
    have less : 2^d * L < k :=
      lt_of_le_of_lt (Nat.mul_le_mul_right L (Nat.pow_le_pow_right (by decide) (Nat.le_succ d))) big
    exact ⟨z,ih less (tree_mono l fun w v => ⟨v.1.1,(hz w v.1.2).mpr v.2⟩),
      ih less (tree_mono r fun w v => ⟨v.1.1,mt (hz w v.1.2).mp v.2⟩)⟩

/-- Split every leaf by two distinct surviving members of the presenting list.
The path budget a counts constraints already accrued at that leaf. -/
theorem split_leaves {D : W → Z → Prop} {H : P → Z → Prop}
    (sep : Function.Injective D) (list : P → Fin k → W)
    (distinct : ∀ p, Function.Injective (list p))
    (good : ∀ p z, (Errors (fun i => D (list p i) z) (H p z)).card ≤ L)
    {S : P → Prop} {T : W → Prop} (a : ℕ) (size : (a+d)*L+1 < k)
    (past : ∀ p, S p → (univ.filter (fun i => ¬ T (list p i))).card ≤ a*L)
    (tree : Tree H d S) : Tree D (d+1) T := by
  classical
  induction d generalizing S T a with
  | zero =>
    obtain ⟨p,hp⟩ := tree
    have card := card_filter_add_card_filter_not (s := univ) (fun i => T (list p i))
    rw [card_univ,Fintype.card_fin] at card
    have enough : 1 < (univ.filter (fun i => T (list p i))).card := by
      have := past p hp
      simp only [Nat.add_zero] at size
      omega
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp enough
    have diff : ∃ z, D (list p i) z ≠ D (list p j) z := by
      by_contra! e
      exact ne (distinct p (sep (funext e)))
    obtain ⟨z,hz⟩ := diff
    have ti := (mem_filter.mp hi).2
    have tj := (mem_filter.mp hj).2
    by_cases e : D (list p i) z
    · exact ⟨z,⟨_,ti,e⟩,_,tj,fun g => hz (propext (iff_of_true e g))⟩
    · have y : D (list p j) z :=
        Classical.byContradiction fun g => hz (propext (iff_of_false e g))
      exact ⟨z,⟨_,tj,y⟩,_,ti,e⟩
  | succ d ih =>
    obtain ⟨z,l,r⟩ := tree
    have next : (a+1+d)*L+1 < k := by rwa [show a+1+d = a+(d+1) by omega]
    have bound (p : P) (hp : S p) (u : W → Prop)
        (ok : ∀ w, T w → D w z = H p z → u w) :
        (univ.filter (fun i => ¬ u (list p i))).card ≤ (a+1)*L := by
      have sub : (univ.filter (fun i => ¬ u (list p i))) ⊆
          (univ.filter (fun i => ¬ T (list p i))) ∪ Errors (fun i => D (list p i) z) (H p z) := by
        intro i hi
        by_cases t : T (list p i)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun q =>
            (mem_filter.mp hi).2 (ok _ t q)⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,t⟩)
      rw [Nat.succ_mul]
      exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (past p hp) (good p z)))
    refine ⟨z,ih (a+1) next ?_ l,ih (a+1) next ?_ r⟩
    · intro p hp
      exact bound p hp.1 (fun w => T w ∧ D w z) (fun _ t e => ⟨t,e.mpr hp.2⟩)
    · intro p hp
      exact bound p hp.1 (fun w => T w ∧ ¬ D w z) (fun _ t e => ⟨t,mt e.mp hp.2⟩)

theorem promoted_rank {D : W → Z → Prop} {H : P → Z → Prop}
    (sep : Function.Injective D) (list : P → Fin k → W)
    (distinct : ∀ p, Function.Injective (list p))
    (good : ∀ p z, (Errors (fun i => D (list p i) z) (H p z)).card ≤ L)
    (big : d*L+1 < k) (h : ¬ Tree D (d+1) (fun _ => True)) :
    ¬ Tree H d (fun _ => True) :=
  fun t => h (split_leaves sep list distinct good 0 (by simpa using big) (by simp) t)

end SparseFO
