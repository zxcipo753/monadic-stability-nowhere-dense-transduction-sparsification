module
public import SparseFO.Lists

@[expose] public section
namespace SparseFO

variable {k n m : ℕ}

/-- The first m tuples in diagonal-first order and their one-entry variant. -/
theorem hard_lists (hk : 2 ≤ k) (hn : 2 ≤ n) (lo : 0 < m) (hi : m < n^k) :
    HardPair (Painted (k := k)) n m := by
  classical
  obtain ⟨f,ord⟩ := ordered_tuples k n
  let i : Fin m := ⟨0,lo⟩
  let a : Fin m → Tuple k n := f ∘ Fin.castLE hi.le
  let cut := f ⟨m,hi⟩
  let last : Fin (n^k) := ⟨n^k-1,by omega⟩
  let y := f last
  let b := Function.update a i y
  have ai : Function.Injective a := f.injective.comp (Fin.castLE_injective _)
  have ar (t) : Listed a t ↔ Key t < Key cut := by
    obtain ⟨j,rfl⟩ := f.surjective t
    rw [show cut = _ from (rfl : cut = f ⟨m,hi⟩),ord]
    constructor
    · rintro ⟨l,hl⟩
      have ej := f.injective (show f (Fin.castLE hi.le l) = f j from hl)
      rw [← ej]
      exact l.isLt
    · intro lt
      exact ⟨⟨j.val,lt⟩,rfl⟩
  have min (t) : ¬ Key t < Key (a i) := by
    obtain ⟨j,rfl⟩ := f.surjective t
    rw [show a i = f (Fin.castLE hi.le i) from rfl,ord]
    exact Nat.not_lt_zero j.val
  have max (t) : ¬ Key y < Key t := by
    obtain ⟨j,rfl⟩ := f.surjective t
    rw [show y = f last from rfl,ord]
    change ¬ n^k-1 < j.val
    omega
  have firstD : Diag (a i) := by
    by_contra bad
    exact min (fun _ => ⟨0,by omega⟩) ((key_less _ _).mpr (.inl ⟨fun _ _ => rfl,bad⟩))
  have lastD : ¬ Diag y := by
    let t : Tuple k n := fun j => ⟨if j.val = 0 then 0 else 1,by split <;> omega⟩
    have ht : ¬ Diag t := by
      intro h
      have e := congrArg Fin.val (h ⟨0,by omega⟩ ⟨1,by omega⟩)
      exact Nat.zero_ne_one e
    exact fun h => max t ((key_less _ _).mpr (.inl ⟨h,ht⟩))
  have fresh (j) : a j ≠ y := fun eq => max cut ((ar y).mp ⟨j,eq⟩)
  have bi : Function.Injective b := by
    intro s t
    by_cases es : s = i <;> by_cases et : t = i
    · exact fun _ => es.trans et.symm
    · simp [b,es,et,(fresh t).symm]
    · simp [b,es,et,fresh s]
    · simpa [b,es,et] using (show a s = a t → s = t from fun e => ai e)
  have br (t) : Listed b t ↔ (Key t < Key cut ∧ t ≠ a i) ∨ t = y := by
    constructor
    · rintro ⟨j,rfl⟩
      by_cases e : j = i
      · exact .inr (by simp [b,e])
      simp only [b,Function.update_of_ne e]
      exact .inl ⟨(ar _).mp ⟨j,rfl⟩,fun eq => e (ai eq)⟩
    · rintro (⟨h,g⟩|rfl)
      · obtain ⟨j,rfl⟩ := (ar _).mpr h
        have e : j ≠ i := fun e => g (congrArg a e)
        exact ⟨j,by simp [b,e]⟩
      · exact ⟨i,by simp [b]⟩
  refine ⟨a,b,ai,bi,paint_cut hk cut (a i) y false _ (fun t => by simp [ar]),
    paint_cut hk cut (a i) y true _ (fun t => by simp [br]),?_,?_,i,?_⟩
  · by_cases h : Diag cut
    · refine .inl fun t ht => ?_
      by_contra ne
      exact (lt_asymm ((ar t).mp ht)) ((key_less _ _).mpr (.inl ⟨h,ne⟩))
    · exact .inr fun t ht => (ar t).mpr ((key_less _ _).mpr (.inl ⟨ht,h⟩))
  · rintro (h|h)
    · exact lastD (h y ((br _).mpr (.inr rfl)))
    · exact ((br _).mp (h _ firstD)).elim (fun z => z.2 rfl) (fresh i)
  · exact fun j hj => (Function.update_of_ne hj _ _).symm

def Legal (a : Fin m → Tuple k n) := Function.Injective a ∧ Painted _ (Listed a)

def ExactLists (k n m : ℕ) : Prop :=
  (∃ t : Protocol (Fin m) (Tuple k n) (Painting k (Fin n)), ∀ a, Legal a →
    Recovers (Listed a) (PaintDecode (Result a t)) ∧ Cost a t = m) ∧
  (∀ O : Type, ∀ dec : O → Rel k (Fin n), ∀ t : Protocol (Fin m) (Tuple k n) O,
    (∀ a, Legal a → Recovers (Listed a) (dec (Result a t))) → ∃ a, Legal a ∧ m ≤ Cost a t) ∧
  (∃ t : Protocol (Fin m) (Tuple k n) Bool, ∀ a,
    (Result a t = true ↔ ComparableDiag (Listed a)) ∧ Cost a t = m) ∧
  (∀ t : Protocol (Fin m) (Tuple k n) Bool,
    (∀ a, Legal a → (Result a t = true ↔ ComparableDiag (Listed a))) →
    ∃ a, Legal a ∧ m ≤ Cost a t)

theorem force_list {O : Type} (pair : HardPair (Painted (k := k)) n m)
    (t : Protocol (Fin m) (Tuple k n) O) (read : O → Prop)
    (correct : ∀ a, Legal a → (read (Result a t) ↔ ComparableDiag (Listed a))) :
    ∃ a, Legal a ∧ m ≤ Cost a t := by
  obtain ⟨a,b,ai,bi,pa,pb,yes,no,i,same⟩ := pair
  have legal (e : Equiv.Perm (Fin m)) : Legal (a ∘ e) :=
    ⟨ai.comp e.injective,by rw [reorder]; exact pa⟩
  have diff (e : Equiv.Perm (Fin m)) (_ : ∀ j ∈ (∅ : Finset (Fin m)), e j = j) :
      Result (a ∘ e) t ≠ Result (b ∘ e) t := by
    have y := (correct _ (legal e)).mpr (by rw [reorder]; exact yes)
    have l : Legal (b ∘ e) := ⟨bi.comp e.injective,by rw [reorder]; exact pb⟩
    intro eq
    rw [eq] at y
    exact no (by simpa only [reorder] using (correct _ l).mp y)
  obtain ⟨e,_,h⟩ := hidden_index a b i same t ∅ (by simp) diff
  exact ⟨_,legal e,by simpa using h⟩

theorem every_length (hk : 2 ≤ k) (hn : 2 ≤ n) (lo : 0 < m) (hi : m < n^k) :
    ExactLists k n m := by
  classical
  let : Nonempty (Tuple k n) := ⟨fun _ => ⟨0,by omega⟩⟩
  have pair := hard_lists hk hn lo hi
  refine ⟨?_,?_,?_,?_⟩
  · have labels : ∀ a : Fin m → Tuple k n, ∃ u : Painting k (Fin n),
        Legal a → Recovers (Listed a) (PaintDecode u) := by
      intro a
      by_cases h : Legal a
      · obtain ⟨u,g⟩ := h.2
        exact ⟨u,fun _ => ⟨Equiv.refl _,g⟩⟩
      exact ⟨fun _ => (false,false,fun _ => (false,false,false,false)),fun l => (h l).elim⟩
    choose finish good using labels
    obtain ⟨t,h⟩ := full_scan finish
    exact ⟨t,fun a l => ⟨by rw [(h a).1]; exact good a l, by simpa using (h a).2⟩⟩
  · intro O dec t h
    exact force_list pair t (fun o => ComparableDiag (dec o)) fun a l =>
      (comparable_iso (h a l)).symm
  · obtain ⟨t,h⟩ := full_scan (fun a : Fin m → Tuple k n => decide (ComparableDiag (Listed a)))
    exact ⟨t,fun a => ⟨by rw [(h a).1]; exact decide_eq_true_iff,by simpa using (h a).2⟩⟩
  · exact fun t h => force_list pair t (· = true) h

theorem half_length (hk : 2 ≤ k) (hn : 4 ≤ n) :
    ExactLists k n (n / 2 * n^(k-1)) := by
  have pos := Nat.pow_pos (show 0 < n by omega) (n := k-1)
  apply every_length hk (by omega) (Nat.mul_pos (by omega) pos)
  have e : n^k = n * n^(k-1) := by
    conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ k by omega),Nat.pow_succ']
  rw [e]
  exact Nat.mul_lt_mul_of_pos_right (by omega) pos

end SparseFO
