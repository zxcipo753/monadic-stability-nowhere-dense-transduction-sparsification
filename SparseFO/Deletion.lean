module
public import SparseFO.Fans

@[expose] public section
open Finset
open scoped Classical
namespace SparseFO

variable {X : Type} {n r m k : ℕ} {E : X → X → Prop}

/-- The pre-deletion vertex sets and the chosen paths, read back towards the
earlier center. Only the deletion consequences are required. The hypothesis
also covers runs that discard further vertices or use nonsimple walks. -/
structure DeletionRun (E : X → X → Prop) (r n : ℕ) where
  c : Fin n → X
  live : Fin n → X → Prop
  path : Fin n → Fin n → Finset X
  present : ∀ j, live j (c j)
  gone : ∀ i j, i < j → ¬ live j (c i)
  inside : ∀ i j, i < j → ∀ x ∈ path i j, live i x
  length : ∀ i j, i < j → (path i j).card ≤ r+1
  walks : ∀ i j, i < j → Within E (· ∈ path i j) (c j) r (c i)
  deleted : ∀ i j l, i < j → j < l → ∀ x ∈ path i j, ¬ live l x

theorem center_injective (d : DeletionRun E r n) : Function.Injective d.c := by
  intro i j h
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (d.gone i j lt (h.symm ▸ d.present j)).elim
  · exact eq
  exact (d.gone j i gt (h ▸ d.present i)).elim

def RunBudget (r : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | k+1, m => RunBudget r k (FanBudget (r+1) (m+1) + 1)

structure Columns (d : DeletionRun E r n) (k m : ℕ) where
  hubs : Finset X
  ids : Finset (Fin n)
  bag : Fin n → Finset X
  rows : hubs.card = k
  enough : m ≤ ids.card
  dead : ∀ j ∈ ids, ∀ x ∈ hubs, ¬ d.live j x
  radius : ∀ j ∈ ids, Rooted E r (d.c j) (bag j)
  touch : ∀ j ∈ ids, ∀ x ∈ hubs, Contact E r (d.c j) (bag j) x
  size : ∀ j ∈ ids, (bag j).card ≤ 1 + k*(r+1)
  freq : ∀ x, (ids.filter fun j => x ∈ bag j).card ≤ k+1

theorem grow_columns (d : DeletionRun E r n) (big : RunBudget r k m ≤ n) :
    Nonempty (Columns d k m) := by
  classical
  induction k generalizing m with
  | zero =>
    refine ⟨⟨∅,univ,fun j => {d.c j},rfl,?_,by simp,?_,by simp,by simp,?_⟩⟩
    · simpa [RunBudget] using big
    · intro j _
      refine ⟨mem_singleton_self _,?_⟩
      intro x hx
      exact within_longer (r := 0) ⟨mem_singleton_self _,(mem_singleton.mp hx).symm⟩ (Nat.zero_le _)
    · intro x
      apply card_le_one.mpr
      intro a ha b hb
      exact center_injective d ((mem_singleton.mp (mem_filter.mp ha).2).symm.trans
        (mem_singleton.mp (mem_filter.mp hb).2))
  | succ k ih =>
    rw [RunBudget] at big
    obtain ⟨C⟩ := ih big
    have non : C.ids.Nonempty := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) C.enough)
    let i := C.ids.min' non
    let s := C.ids.erase i
    have later (j) (hj : j ∈ s) : i < j := min'_lt_of_mem_erase_min' _ non hj
    have cnt : FanBudget (r+1) (m+1) ≤ s.card := by
      rw [show s = C.ids.erase i from rfl,card_erase_of_mem (min'_mem _ non)]
      have := C.enough
      omega
    obtain ⟨t,h,A,sub,ct,good,dis⟩ := extract_fan d.c (center_injective d) s (d.path i) (d.c i)
      (fun j hj => d.length i j (later j hj)) (fun j hj => d.walks i j (later j hj)) cnt
    have nt : t.Nonempty := card_pos.mp (by omega)
    let l := t.min' nt
    have hl : l ∈ t := min'_mem _ _
    have fresh : h ∉ C.hubs := fun hh => C.dead i (min'_mem _ non) h hh
      (d.inside i l (later l (sub hl)) h (good l hl).1)
    let u := t.erase l
    have ut : u ⊆ t := erase_subset _ _
    have old : u ⊆ C.ids := ut.trans (sub.trans (erase_subset _ _))
    let B := fun j => C.bag j ∪ A j
    refine ⟨⟨insert h C.hubs,u,B,by rw [card_insert_of_notMem fresh,C.rows],?_,?_,?_,?_,?_,?_⟩⟩
    · simp [u,card_erase_of_mem hl,ct]
    · intro j hj x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact d.deleted i l j (later l (sub hl)) (min'_lt_of_mem_erase_min' _ nt hj) _
          (good l hl).1
      exact C.dead j (old hj) x hx
    · intro j hj
      obtain ⟨a,b⟩ := C.radius j (old hj)
      refine ⟨mem_union_left _ a,fun x hx => ?_⟩
      rcases mem_union.mp hx with hx|hx
      · exact within_mono (b _ hx) fun _ => mem_union_left _
      exact within_mono ((good j (ut hj)).2.2.1.2 _ hx) fun _ => mem_union_right _
    · intro j hj x hx
      have extend {S : Finset X} (ss : S ⊆ B j) (e : Contact E r (d.c j) S x) :
          Contact E r (d.c j) (B j) x := by
        obtain ⟨⟨y,hy,ey⟩,reach⟩ := e
        exact ⟨⟨y,ss hy,ey⟩,within_mono reach fun _ => Or.imp_left (fun a => ss a)⟩
      rcases mem_insert.mp hx with rfl|hx
      · exact extend subset_union_right (good j (ut hj)).2.2.2
      exact extend subset_union_left (C.touch j (old hj) x hx)
    · intro j hj
      have ca := (card_le_card (good j (ut hj)).2.1).trans (d.length i j (later j (sub (ut hj))))
      have cb := C.size j (old hj)
      have cc := card_union_le (C.bag j) (A j)
      rw [Nat.succ_mul]
      unfold B
      omega
    · intro x
      have one : (u.filter fun j => x ∈ A j).card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        obtain ⟨ha,ea⟩ := mem_filter.mp ha
        obtain ⟨hb,eb⟩ := mem_filter.mp hb
        exact Classical.byContradiction fun e =>
          disjoint_left.mp (dis a (ut ha) b (ut hb) e) ea eb
      have inc : (u.filter fun j => x ∈ B j) ⊆
          (C.ids.filter fun j => x ∈ C.bag j) ∪ (u.filter fun j => x ∈ A j) := by
        intro j hj
        obtain ⟨hj,e⟩ := mem_filter.mp hj
        rcases mem_union.mp e with e|e
        · exact mem_union_left _ (mem_filter.mpr ⟨old hj,e⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨hj,e⟩)
      exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add (C.freq x) one))

theorem deletion_minor (d : DeletionRun E r n) (simple : Simple E)
    (big : RunBudget r k ((k + k*(1+k*(r+1)))*(k+1)+1) ≤ n) :
    CliqueMinor E r k := by
  classical
  obtain ⟨C⟩ := grow_columns d big
  have enough : (C.hubs.card + k*(1+k*(r+1)))*(k+1) < C.ids.card := by
    rw [C.rows]
    exact C.enough
  obtain ⟨f,hf,away,dis⟩ := avoid_sets _ _ _ _ C.size C.freq C.hubs enough
  let e := (equivFinOfCardEq C.rows).symm
  let h := fun i => (e i).val
  let S := fun i x => x ∈ C.bag (f i) ∨ x = h i
  refine ⟨S,fun i => d.c (f i),fun i => Or.inl (C.radius _ (hf i)).1,?_,?_,?_⟩
  · intro i j x hi hj
    rcases hi with hi|rfl <;> rcases hj with hj|hj
    · exact Classical.byContradiction fun ne => disjoint_left.mp (dis i j ne) hi hj
    · exact (disjoint_left.mp (away i) hi (hj.symm ▸ (e j).property)).elim
    · exact (disjoint_left.mp (away j) hj (e i).property).elim
    exact e.injective (Subtype.ext hj)
  · intro i x hx
    rcases hx with hx|rfl
    · exact within_mono ((C.radius _ (hf i)).2 _ hx) fun _ => Or.inl
    exact (C.touch _ (hf i) _ (e i).property).2
  · intro i j _
    obtain ⟨y,hy,edge⟩ := (C.touch _ (hf j) _ (e i).property).1
    exact ⟨h i,y,Or.inr rfl,Or.inl hy,simple.2 _ _ edge⟩

def NowhereDense (K : ∀ X : Type, (X → X → Prop) → Prop) :=
  ∀ r, ∃ b, ∀ X E, K X E → ¬ CliqueMinor E r b

theorem bounded_deletions {K : ∀ X : Type, (X → X → Prop) → Prop} (nd : NowhereDense K)
    (r : ℕ) : ∃ bound, ∀ (X : Type) (E : X → X → Prop), K X E → Simple E →
      ∀ n, DeletionRun E r n → n < bound := by
  obtain ⟨k,ban⟩ := nd r
  exact ⟨RunBudget r k ((k + k*(1+k*(r+1)))*(k+1)+1), fun X E h s _ d =>
    lt_of_not_ge fun big => ban X E h (deletion_minor d s big)⟩

end SparseFO
