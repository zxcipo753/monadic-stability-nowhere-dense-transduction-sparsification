module
public import SparseFO.Minors
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
open Finset
open scoped Classical
namespace SparseFO

variable {X I : Type} {E : X → X → Prop} {r k m : ℕ}

theorem within_mono {P Q : X → Prop} {c x : X} (h : Within E P c r x)
    (sub : ∀ v, P v → Q v) : Within E Q c r x := by
  induction r generalizing x with
  | zero => exact ⟨sub _ h.1,h.2⟩
  | succ r ih =>
    rcases h with h|⟨hx,z,hz,e⟩
    · exact Or.inl (ih h)
    exact Or.inr ⟨sub _ hx,z,ih hz,e⟩

theorem within_end {P : X → Prop} {c x : X} (h : Within E P c r x) : P x := by
  induction r with
  | zero => exact h.2 ▸ h.1
  | succ _ ih => exact h.elim ih And.left

theorem within_longer {P : X → Prop} {c x : X} (h : Within E P c r x) (le : r ≤ k) :
    Within E P c k x := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem within_ball {P : X → Prop} {c x : X} (h : Within E P c r x) (le : r ≤ k) :
    Within E (Within E P c k) c r x := by
  induction r generalizing x with
  | zero => exact ⟨within_longer (E := E) (r := 0) ⟨h.1,rfl⟩ le,h.2⟩
  | succ r ih =>
    have h' := within_longer h le
    rcases h with h|⟨_,z,hz,e⟩
    · exact Or.inl (ih h (by omega))
    exact Or.inr ⟨h',z,ih hz (by omega),e⟩

/-- Stop just before the first visit to a specified vertex. -/
theorem trim_walk {P : X → Prop} {c x z : X} (h : Within E P c r x) (ne : c ≠ z) :
    Within E (fun y => P y ∧ y ≠ z) c r x ∨
      ∃ y d, d < r ∧ Within E (fun v => P v ∧ v ≠ z) c d y ∧ E y z := by
  induction r generalizing x with
  | zero => exact Or.inl ⟨⟨h.1,ne⟩,h.2⟩
  | succ r ih =>
    rcases h with h|⟨hx,y,hy,e⟩
    · exact (ih h).imp Or.inl (fun ⟨v,d,lt,a,b⟩ => ⟨v,d,Nat.lt_succ_of_lt lt,a,b⟩)
    rcases ih hy with p|⟨v,d,lt,a,b⟩
    · by_cases he : x = z
      · exact Or.inr ⟨y,r,Nat.lt_succ_self _,p,he ▸ e⟩
      exact Or.inl (Or.inr ⟨⟨hx,he⟩,y,p,e⟩)
    exact Or.inr ⟨v,d,Nat.lt_succ_of_lt lt,a,b⟩

/-- Greedy disjoint selection when each vertex occurs at most B times. -/
theorem avoid_sets (s : Finset I) (A : I → Finset X) (K B : ℕ)
    (size : ∀ i ∈ s, (A i).card ≤ K)
    (freq : ∀ x, (s.filter fun i => x ∈ A i).card ≤ B)
    (F : Finset X) (big : (F.card + m*K)*B < s.card) :
    ∃ f : Fin m → I, (∀ i, f i ∈ s) ∧ (∀ i, Disjoint (A (f i)) F) ∧
      ∀ i j, i ≠ j → Disjoint (A (f i)) (A (f j)) := by
  classical
  induction m generalizing F with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ m ih =>
    let bad := fun x => s.filter fun i => x ∈ A i
    have lt : (F.biUnion bad).card < s.card :=
      lt_of_le_of_lt (card_biUnion_le_card_mul _ _ _ (fun x _ => freq x))
        (lt_of_le_of_lt (Nat.mul_le_mul_right B (Nat.le_add_right _ _)) big)
    obtain ⟨a,ha,free⟩ := exists_mem_notMem_of_card_lt_card lt
    have dis : Disjoint (A a) F :=
      disjoint_left.mpr fun x hx hf => free (mem_biUnion.mpr ⟨x,hf,mem_filter.mpr ⟨ha,hx⟩⟩)
    have less : ((F ∪ A a).card + m*K)*B < s.card := by
      apply lt_of_le_of_lt _ big
      apply Nat.mul_le_mul_right
      have := card_union_le F (A a)
      have := size a ha
      rw [Nat.succ_mul]
      omega
    obtain ⟨f,hf,fd,ff⟩ := ih _ less
    refine ⟨Fin.cons a f,Fin.cases ha hf,Fin.cases dis (fun i =>
      (disjoint_union_right.mp (fd i)).1),?_⟩
    intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (e rfl).elim
    · rename_i j
      exact (disjoint_union_right.mp (fd j)).2.symm
    · rename_i i
      exact (disjoint_union_right.mp (fd i)).2
    · exact ff _ _ (fun h => e (congrArg Fin.succ h))

def FanBudget : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, m => m*k*FanBudget k m + 2

def Rooted (E : X → X → Prop) (r : ℕ) (c : X) (S : Finset X) :=
  c ∈ S ∧ ∀ x ∈ S, Within E (· ∈ S) c r x

def Contact (E : X → X → Prop) (r : ℕ) (c : X) (S : Finset X) (z : X) :=
  (∃ y ∈ S, E y z) ∧ Within E (fun x => x ∈ S ∨ x = z) c r z

/-- If many surviving walks use the same vertex, take it as the next target
and discard the old target. Otherwise use the bounded frequency estimate. -/
theorem extract_fan (c : I → X) (inj : Function.Injective c)
    (s : Finset I) (P : I → Finset X) (z : X)
    (size : ∀ j ∈ s, (P j).card ≤ k)
    (walk : ∀ j ∈ s, Within E (· ∈ P j) (c j) r z)
    (big : FanBudget k m ≤ s.card) :
    ∃ (t : Finset I) (h : X) (A : I → Finset X),
      t ⊆ s ∧ t.card = m ∧
      (∀ j ∈ t, h ∈ P j ∧ A j ⊆ P j ∧ Rooted E r (c j) (A j) ∧ Contact E r (c j) (A j) h) ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (A i) (A j) := by
  classical
  induction k generalizing s P z with
  | zero =>
    obtain ⟨j,hj⟩ := card_pos.mp big
    exact ((Nat.not_lt_of_le (size j hj)) (card_pos.mpr ⟨z,within_end (walk j hj)⟩)).elim
  | succ k ih =>
    let u := s.filter fun j => c j ≠ z
    have hu : m*k*FanBudget k m < u.card := by
      have few : (s.filter fun j => c j = z).card ≤ 1 := card_le_one.mpr fun i hi j hj =>
        inj ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      have h := card_filter_add_card_filter_not (s := s) (fun j => c j = z)
      rw [FanBudget] at big
      change (s.filter fun j => c j = z).card + u.card = s.card at h
      omega
    let B := fun j => Within E (fun x => x ∈ P j ∧ x ≠ z) (c j) r
    let A := fun j => (P j).filter (B j)
    have sub (j) : A j ⊆ P j := filter_subset _ _
    have mem (j x) (a : B j x) : x ∈ A j := mem_filter.mpr ⟨(within_end a).1,a⟩
    have small (j) (hj : j ∈ u) : (A j).card ≤ k := by
      have inc : A j ⊆ (P j).erase z := by
        intro x hx
        exact mem_erase.mpr ⟨(within_end (mem_filter.mp hx).2).2,(mem_filter.mp hx).1⟩
      exact Nat.le_of_lt_succ ((card_le_card inc).trans_lt
        ((card_erase_lt_of_mem (within_end (walk j (mem_filter.mp hj).1))).trans_le
          (size j (mem_filter.mp hj).1)))
    have core (j x) (hx : x ∈ A j) : Within E (· ∈ A j) (c j) r x :=
      within_mono (within_ball (mem_filter.mp hx).2 le_rfl) (mem j)
    by_cases many : ∃ x, FanBudget k m ≤ (u.filter fun j => x ∈ A j).card
    · obtain ⟨x,hx⟩ := many
      obtain ⟨t,h,F,ts,ct,good,dis⟩ := ih _ A x
        (fun j hj => small j (mem_filter.mp hj).1)
        (fun j hj => core j x (mem_filter.mp hj).2) hx
      refine ⟨t,h,F,fun j hj => (mem_filter.mp (mem_filter.mp (ts hj)).1).1,ct,?_,dis⟩
      intro j hj
      obtain ⟨a,b,d⟩ := good j hj
      exact ⟨sub j a,b.trans (sub j),d⟩
    have few (x) : (u.filter fun j => x ∈ A j).card ≤ FanBudget k m :=
      (lt_of_not_ge (fun h => many ⟨x,h⟩)).le
    obtain ⟨f,hf,_,dis⟩ := avoid_sets (m := m) u A k _ small few ∅ (by simpa using hu)
    have good (j) (hj : j ∈ u) : Rooted E r (c j) (A j) ∧ Contact E r (c j) (A j) z := by
      obtain ⟨hs,ne⟩ := mem_filter.mp hj
      have hc : c j ∈ P j := by
        have center {v d} (p : Within E (· ∈ P j) (c j) d v) : c j ∈ P j := by
          induction d generalizing v with
          | zero => exact p.1
          | succ _ ih => exact p.elim ih fun ⟨_,_,q,_⟩ => ih q
        exact center (walk j hs)
      refine ⟨⟨mem j _ (within_longer (r := 0) ⟨⟨hc,ne⟩,rfl⟩ (Nat.zero_le _)),core j⟩,?_⟩
      rcases trim_walk (walk j hs) ne with p|⟨y,d,lt,a,b⟩
      · exact ((within_end p).2 rfl).elim
      refine ⟨⟨y,mem j _ (within_longer a lt.le),b⟩,?_⟩
      apply within_longer (r := d+1) _ lt
      exact Or.inr ⟨Or.inr rfl,y,within_mono (within_ball a lt.le)
        (fun v hv => Or.inl (mem j v hv)),b⟩
    have fi : Function.Injective f := by
      intro i j e
      by_contra ne
      have h := (good _ (hf i)).1.1
      exact disjoint_left.mp (dis i j ne) h (e ▸ h)
    refine ⟨univ.image f,z,A,?_,by rw [card_image_of_injective _ fi,card_univ,Fintype.card_fin],?_,?_⟩
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact (mem_filter.mp (hf i)).1
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact ⟨within_end (walk _ (mem_filter.mp (hf i)).1),sub _,good _ (hf i)⟩
    · intro i hi j hj ne
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      obtain ⟨b,_,rfl⟩ := mem_image.mp hj
      exact dis a b (fun e => ne (congrArg f e))

end SparseFO
