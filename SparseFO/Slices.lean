module
public import SparseFO.Thinning

@[expose] public section
namespace SparseFO

variable {A B C : Type} {n m : ℕ}

theorem ladder_smaller {D : A → B → Prop} (le : n ≤ m) (h : Ladder D m) : Ladder D n := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a ∘ Fin.castLE le,b ∘ Fin.castLE le,fun i j => h _ _⟩

def EvenPos (i : Fin n) : Fin (2*n+2) := ⟨2*i.val+1,by omega⟩
def OddPos (i : Fin n) : Fin (2*n+2) := ⟨2*i.val+2,by omega⟩

theorem interleave {D : A → B → Prop} (a : Fin (2*n+2) → A) (b : Fin (2*n+2) → B)
    (h : ∀ i j : Fin (2*n+2), 0 < i → i < j → j.val < 2*n+1 → D (a i) (b j) ∧ ¬ D (a j) (b i)) :
    Ladder D n := by
  refine ⟨a ∘ EvenPos,b ∘ OddPos,fun i j => ?_⟩
  by_cases le : i ≤ j
  · exact iff_of_true (h (EvenPos i) (OddPos j) (by change 0 < 2*i.val+1; omega)
      (by change 2*i.val+1 < 2*j.val+2; omega) (by change 2*j.val+2 < 2*n+1; omega)).1 le
  exact iff_of_false (h (OddPos j) (EvenPos i) (by change 0 < 2*j.val+2; omega)
    (by change 2*j.val+2 < 2*i.val+1; omega) (by change 2*i.val+1 < 2*n+1; omega)).2 le

theorem equal_orders {D : A → B → Prop} (low : ¬ Ladder D n)
    (a : Fin (2*n+2) → A) (b : Fin (2*n+2) → B) (p q : Prop)
    (h : ∀ i j : Fin (2*n+2), 0 < i → i < j → j.val < 2*n+1 →
      D (a i) (b j) = p ∧ D (a j) (b i) = q) : p = q := by
  apply propext
  constructor
  · intro hp
    by_contra hq
    apply low (interleave a b ?_)
    intro i j hi ij hj
    obtain ⟨s,t⟩ := h i j hi ij hj
    exact ⟨s.mpr hp,mt t.mp hq⟩
  · intro hq
    by_contra hp
    apply low (ladder_flip (interleave (D := flip D) b a ?_))
    intro i j hi ij hj
    obtain ⟨s,t⟩ := h i j hi ij hj
    exact ⟨t.mpr hq,mt s.mp hp⟩

abbrev Six := Prop × Prop × Prop × Prop × Prop × Prop

def Orders (D : A → B → C → Prop) {I : Type}
    (a : I → A) (b : I → B) (z : I → C) (i j k : I) : Six :=
  (D (a i) (b j) (z k),D (a i) (b k) (z j),D (a j) (b i) (z k),
    D (a k) (b i) (z j),D (a j) (b k) (z i),D (a k) (b j) (z i))

def LowSlices (D : A → B → C → Prop) (n : ℕ) :=
  (∀ a, ¬ Ladder (D a) n) ∧ (∀ b, ¬ Ladder (fun a z => D a b z) n) ∧
  ∀ z, ¬ Ladder (fun a b => D a b z) n

theorem flatten_orders {D : A → B → C → Prop} (small : LowSlices D n)
    (a : Fin (2*n+2) → A) (b : Fin (2*n+2) → B) (z : Fin (2*n+2) → C) (bits : Six)
    (h : ∀ i j k, i < j → j < k → Orders D a b z i j k = bits) :
    ∃ e : Prop, ∀ i j k, i ≠ j → i ≠ k → j ≠ k → D (a i) (b j) (z k) = e := by
  obtain ⟨u,v,w,x,y,t⟩ := bits
  let l : Fin (2*n+2) := ⟨2*n+1,by omega⟩
  have H (i j k) (ij : i < j) (jk : j < k) := (h i j k ij jk)
  simp only [Orders,Prod.mk.injEq] at H
  have uv : u = v := equal_orders (small.1 (a 0)) b z u v fun i j hi ij _ =>
    ⟨(H 0 i j hi ij).1,(H 0 i j hi ij).2.1⟩
  have uw : u = w := equal_orders (small.2.2 (z l)) a b u w fun i j _ ij hj =>
    ⟨(H i j l ij hj).1,(H i j l ij hj).2.2.1⟩
  have wx : w = x := equal_orders (small.2.1 (b 0)) a z w x fun i j hi ij _ =>
    ⟨(H 0 i j hi ij).2.2.1,(H 0 i j hi ij).2.2.2.1⟩
  have vy : v = y := equal_orders (small.2.1 (b l)) a z v y fun i j _ ij hj =>
    ⟨(H i j l ij hj).2.1,(H i j l ij hj).2.2.2.2.1⟩
  have yt : y = t := equal_orders (small.2.2 (z 0)) a b y t fun i j hi ij _ =>
    ⟨(H 0 i j hi ij).2.2.2.2.1,(H 0 i j hi ij).2.2.2.2.2⟩
  subst t y x w v
  refine ⟨u,fun i j k ij ik jk => ?_⟩
  rcases lt_or_gt_of_ne ij with a|a
  · rcases lt_or_gt_of_ne jk with b|b
    · exact (H i j k a b).1
    rcases lt_or_gt_of_ne ik with c|c
    · exact (H i k j c b).2.1
    exact (H k i j c a).2.2.2.2.1
  rcases lt_or_gt_of_ne ik with b|b
  · exact (H j i k a b).2.2.1
  rcases lt_or_gt_of_ne jk with c|c
  · exact (H j k i c b).2.2.2.1
  exact (H k j i c a).2.2.2.2.2

def MarkedSlice (D : A → B → C → Prop) (S : Finset C) (e : Prop) (a : A) (b : B) :=
  (∃ z ∈ S, D a b z ≠ e) ≠ e

/-- The diagonal in the last two blocks survives one finite unary mark.
No injectivity of the sequence z is required. -/
theorem recover_diagonal {D : A → B → C → Prop}
    (a : Fin (2*n+2) → A) (b : Fin (2*n+2) → B) (z : Fin (2*n+2) → C)
    (h : ∀ i j, D (a i) (b j) (z j) ↔ i ≤ j) (e : Prop)
    (flat : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → D (a i) (b j) (z k) = e) :
    ∃ S, Ladder (MarkedSlice D S e) n := by
  classical
  let S := Finset.univ.image (z ∘ OddPos)
  refine ⟨S,a ∘ EvenPos,b ∘ OddPos,fun i j => ?_⟩
  have key : (∃ v ∈ S, D (a (EvenPos i)) (b (OddPos j)) v ≠ e) ↔
      D (a (EvenPos i)) (b (OddPos j)) (z (OddPos j)) ≠ e := by
    constructor
    · rintro ⟨v,hv,ne⟩
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
      by_cases eq : OddPos j = OddPos k
      · rw [eq]
        rw [eq] at ne
        exact ne
      exact (ne (flat _ _ _ (show EvenPos i ≠ OddPos j by intro h; have v : 2*i.val+1 = 2*j.val+2 := congrArg Fin.val h; omega)
        (show EvenPos i ≠ OddPos k by intro h; have v : 2*i.val+1 = 2*k.val+2 := congrArg Fin.val h; omega) eq)).elim
    exact fun ne => ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,ne⟩
  simp only [MarkedSlice,Function.comp_apply,propext key,propext (h (EvenPos i) (OddPos j))]
  have ord : EvenPos i ≤ OddPos j ↔ i ≤ j := by change 2*i.val+1 ≤ 2*j.val+2 ↔ i.val ≤ j.val; omega
  rw [ord]
  by_cases he : e <;> simp [he]

theorem slice_bound (n : ℕ) :
    ∃ N, ∀ (A B C : Type) (D : A → B → C → Prop), LowSlices D n →
      (∀ S e, ¬ Ladder (MarkedSlice D S e) n) →
      ¬ Ladder (fun a (p : B × C) => D a p.1 p.2) N := by
  obtain ⟨N,hN⟩ := triple_ramsey Six (2*n+2)
  refine ⟨N+1,?_⟩
  rintro A B C D small bound ⟨a,b,lad⟩
  let idx := fun i : ℕ => (⟨min i N,by omega⟩ : Fin (N+1))
  obtain ⟨v,bits,mono,lt,eq⟩ := hN (Orders D (a ∘ idx)
    (fun i => (b (idx i)).1) (fun i => (b (idx i)).2))
  let g := idx ∘ v
  have inc : StrictMono g := by
    intro i j ij
    have := mono ij
    have := lt j
    unfold g idx
    simp only [Function.comp_apply,Fin.mk_lt_mk]
    omega
  obtain ⟨e,flat⟩ := flatten_orders small (a ∘ g) (fun i => (b (g i)).1)
    (fun i => (b (g i)).2) bits eq
  obtain ⟨S,hs⟩ := recover_diagonal _ _ _ (D := D)
    (fun i j => (lad (g i) (g j)).trans inc.le_iff_le) e flat
  exact bound S e hs

end SparseFO
