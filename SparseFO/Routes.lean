module
public import SparseFO.Deletion

@[expose] public section
open Finset
namespace SparseFO

variable {X : Type} {E J : X → X → Prop} {s u : Finset X} {h t : ℕ}

/-- A subgraph subdivision, with one track per unordered pair, oriented by index.
The tracks include both endpoints at positions 0 and h. -/
structure Routes (E : X → X → Prop) (s : Finset X) (t h : ℕ) where
  root : Fin t → X
  path : Fin t → Fin t → ℕ → X
  pos : 0 < h
  inj : Function.Injective root
  mem : ∀ i, root i ∈ s
  start : ∀ i j, i < j → path i j 0 = root i
  stop : ∀ i j, i < j → path i j h = root j
  inside : ∀ i j, i < j → ∀ k, k ≤ h → path i j k ∈ s
  edge : ∀ i j, i < j → ∀ k, k < h → E (path i j k) (path i j (k+1))
  away : ∀ i j, i < j → ∀ k, 0 < k → k < h → ∀ a, path i j k ≠ root a
  unique : ∀ i j, i < j → ∀ k, 0 < k → k < h →
    ∀ a b, a < b → ∀ l, 0 < l → l < h → path i j k = path a b l →
      i = a ∧ j = b ∧ k = l

/-- Distinct edges have distinct new vertices, disjoint from the old ground set. -/
structure Bisection (E J : X → X → Prop) (s u : Finset X) where
  mid : X → X → X
  sub : u ⊆ s
  fresh : ∀ x y, J x y → mid x y ∉ u
  mem : ∀ x y, J x y → mid x y ∈ s
  left : ∀ x y, J x y → E x (mid x y)
  right : ∀ x y, J x y → E (mid x y) y
  separate : ∀ x y z w, J x y → J z w → mid x y = mid z w →
    (x = z ∧ y = w) ∨ (x = w ∧ y = z)

theorem track_interior (R : Routes J u t h)
    {i j a b : Fin t} (ij : i < j) (ab : a < b)
    {k l : ℕ} (hk : 0 < k) (kh : k < h) (lh : l ≤ h)
    (eq : R.path i j k = R.path a b l) : i = a ∧ j = b ∧ k = l := by
  by_cases z : l = 0
  · exact (R.away i j ij k hk kh a (eq.trans (z.symm ▸ R.start a b ab))).elim
  by_cases e : l = h
  · exact (R.away i j ij k hk kh b (eq.trans (e.symm ▸ R.stop a b ab))).elim
  exact R.unique i j ij k hk kh a b ab l (by omega) (by omega) eq

theorem track_edge (R : Routes J u t h)
    {i j a b : Fin t} (ij : i < j) (ab : a < b)
    {k l : ℕ} (kh : k < h) (lh : l < h)
    (eq : (R.path i j k = R.path a b l ∧ R.path i j (k+1) = R.path a b (l+1)) ∨
      (R.path i j k = R.path a b (l+1) ∧ R.path i j (k+1) = R.path a b l)) :
    i = a ∧ j = b ∧ k = l := by
  rcases eq with ⟨e,f⟩|⟨e,f⟩
  · by_cases z : k = 0
    · subst k
      by_cases y : l = 0
      · subst l
        rw [R.start i j ij,R.start a b ab] at e
        have ia := R.inj e
        by_cases q : 1 < h
        · exact track_interior R ij ab (k := 1) (by omega) q (by omega : 1 ≤ h) f |>.imp_right
            (fun p => ⟨p.1,rfl⟩)
        have one : 0+1 = h := by omega
        rw [one,R.stop i j ij,R.stop a b ab] at f
        exact ⟨ia,R.inj f,rfl⟩
      have := (track_interior R ab ij (by omega) lh kh.le e.symm).2.2
      omega
    exact track_interior R ij ab (by omega) kh lh.le e
  by_cases z : k = 0
  · subst k
    by_cases q : l+1 < h
    · have := (track_interior R ab ij (by omega) q kh.le e.symm).2.2
      omega
    rw [show l+1 = h by omega,R.start i j ij,R.stop a b ab] at e
    have ib := R.inj e
    by_cases y : l = 0
    · rw [y,show 0+1 = h by omega,R.stop i j ij,R.start a b ab] at f
      have ja := R.inj f
      omega
    have := (track_interior R ab ij (by omega) lh (by omega) f.symm).1
    omega
  obtain ⟨rfl,rfl,kl⟩ := track_interior R ij ab (by omega) kh (by omega) e
  by_cases y : l = 0
  · subst l
    rw [R.start i j ij] at f
    by_cases endp : k+1 = h
    · rw [endp,R.stop i j ij] at f
      exact (ij.ne (R.inj f.symm)).elim
    exact (R.away i j ij (k+1) (by omega) (by omega) i f).elim
  have := (track_interior R ij ij (by omega) lh (by omega) f.symm).2.2
  omega

def BisectPath (R : Routes J u t h) (B : Bisection E J s u) (i j : Fin t) (k : ℕ) :=
  if k % 2 = 0 then R.path i j (k/2)
  else B.mid (R.path i j (k/2)) (R.path i j (k/2+1))

theorem lift_routes (R : Routes J u t h) (B : Bisection E J s u) :
    Nonempty (Routes E s t (2*h)) := by
  have even (i j k) : BisectPath R B i j (2*k) = R.path i j k := by
    simp [BisectPath]
  have odd (i j k) : BisectPath R B i j (2*k+1) =
      B.mid (R.path i j k) (R.path i j (k+1)) := by
    unfold BisectPath
    rw [ite_eq_right (by omega : (2*k+1)%2 ≠ 0),show (2*k+1)/2 = k by omega]
  have parity (k : ℕ) : ∃ n, k = 2*n ∨ k = 2*n+1 := ⟨k/2,by omega⟩
  refine ⟨⟨R.root,BisectPath R B,Nat.mul_pos (by decide) R.pos,R.inj,fun i => B.sub (R.mem i),
    fun i j ij => (even i j 0).trans (R.start i j ij),
    fun i j ij => (even i j h).trans (R.stop i j ij),?_,?_,?_,?_⟩⟩
  · intro i j ij k kh
    obtain ⟨n,rfl|rfl⟩ := parity k
    · rw [even]
      exact B.sub (R.inside i j ij n (by omega))
    rw [odd]
    exact B.mem _ _ (R.edge i j ij n (by omega))
  · intro i j ij k kh
    obtain ⟨n,rfl|rfl⟩ := parity k
    · rw [even,odd]
      exact B.left _ _ (R.edge i j ij n (by omega))
    rw [odd,show 2*n+1+1 = 2*(n+1) by omega,even]
    exact B.right _ _ (R.edge i j ij n (by omega))
  · intro i j ij k hk kh a
    obtain ⟨n,rfl|rfl⟩ := parity k
    · rw [even]
      exact R.away i j ij n (by omega) (by omega) a
    rw [odd]
    exact fun eq => B.fresh _ _ (R.edge i j ij n (by omega)) (eq.symm ▸ R.mem a)
  intro i j ij k hk kh a b ab l hl lh eq
  obtain ⟨n,rfl|rfl⟩ := parity k <;> obtain ⟨m,rfl|rfl⟩ := parity l
  · rw [even,even] at eq
    obtain ⟨rfl,rfl,rfl⟩ := R.unique i j ij n (by omega) (by omega) a b ab m (by omega) (by omega) eq
    exact ⟨rfl,rfl,rfl⟩
  · rw [even,odd] at eq
    exact (B.fresh _ _ (R.edge a b ab m (by omega)) (eq ▸ R.inside i j ij n (by omega))).elim
  · rw [odd,even] at eq
    exact (B.fresh _ _ (R.edge i j ij n (by omega)) (eq.symm ▸ R.inside a b ab m (by omega))).elim
  rw [odd,odd] at eq
  have nh : n < h := by omega
  have mh : m < h := by omega
  obtain ⟨rfl,rfl,rfl⟩ := track_edge R ij ab nh mh
    (B.separate _ _ _ _ (R.edge i j ij n nh) (R.edge a b ab m mh) eq)
  exact ⟨rfl,rfl,rfl⟩

def RouteBag (R : Routes E s t h) (i : Fin t) (x : X) :=
  x = R.root i ∨ ∃ j, i < j ∧ ∃ k, 0 < k ∧ k < h ∧ x = R.path i j k

theorem track_reach (R : Routes E s t h) (i j : Fin t) (ij : i < j)
    (k : ℕ) (kh : k < h) : Within E (RouteBag R i) (R.root i) k (R.path i j k) := by
  induction k with
  | zero => exact ⟨Or.inl rfl,(R.start i j ij).symm⟩
  | succ k ih =>
    exact Or.inr ⟨Or.inr ⟨j,ij,_,Nat.succ_pos _,kh,rfl⟩,_,ih (by omega),R.edge i j ij k (by omega)⟩

theorem routes_minor (R : Routes E s t h) (simple : Simple E) {r m : ℕ} (hr : h ≤ r)
    (mt : m ≤ t) : CliqueMinor E r m := by
  let f := Fin.castLE mt
  have touch (i j : Fin t) (ij : i < j) :
      ∃ x y, RouteBag R i x ∧ RouteBag R j y ∧ E x y := by
    have := R.pos
    have lt : h-1 < h := by omega
    have edge := R.edge i j ij _ lt
    rw [show h-1+1 = h by omega,R.stop i j ij] at edge
    exact ⟨_,_,within_end (track_reach R i j ij _ lt),Or.inl rfl,edge⟩
  refine ⟨RouteBag R ∘ f,R.root ∘ f,fun _ => Or.inl rfl,?_,?_,?_⟩
  · intro i j x hi hj
    have eq : f i = f j := by
      rcases hi with rfl|⟨a,ia,k,hk,kh,rfl⟩ <;> rcases hj with e|⟨b,jb,l,hl,lh,e⟩
      · exact R.inj e
      · exact (R.away _ _ jb l hl lh _ e.symm).elim
      · exact (R.away _ _ ia k hk kh _ e).elim
      exact (R.unique _ _ ia k hk kh _ _ jb l hl lh e).1
    exact Fin.ext (congrArg (@Fin.val t) eq)
  · intro i x hx
    rcases hx with rfl|⟨j,ij,k,_,kh,rfl⟩
    · exact within_longer (r := 0) ⟨Or.inl rfl,rfl⟩ (Nat.zero_le _)
    exact within_longer (track_reach R _ _ ij k kh) (kh.le.trans hr)
  intro i j ne
  rcases lt_or_gt_of_ne ne with l|g
  · exact touch (f i) (f j) l
  obtain ⟨x,y,hx,hy,e⟩ := touch (f j) (f i) g
  exact ⟨y,x,hy,hx,simple.2 x y e⟩

end SparseFO
