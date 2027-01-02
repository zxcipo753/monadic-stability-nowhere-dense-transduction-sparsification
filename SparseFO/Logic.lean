module
public import SparseFO.Limits
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sort
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section
namespace SparseFO

abbrev Rel (k : ℕ) (X : Type) := (Fin k → X) → Prop
abbrev Family (k : ℕ) := ∀ X : Type, Rel k X → Prop

/-- FO on tagged copies of a single k-ary relation. The relation atom reads
the origins. Requiring equal tags additionally gives the within-copy atom.
Variables use de Bruijn indices, with the newest binder at index zero. -/
inductive FO (k c p : ℕ) : ℕ → Type where
  | eq {n} : Fin n → Fin n → FO k c p n
  | origin {n} : Fin n → Fin n → FO k c p n
  | tag {n} : Fin n → Fin c → FO k c p n
  | mark {n} : Fin n → Fin p → FO k c p n
  | atom {n} : (Fin k → Fin n) → FO k c p n
  | neg {n} : FO k c p n → FO k c p n
  | conj {n} : FO k c p n → FO k c p n → FO k c p n
  | ex {n} : FO k c p (n+1) → FO k c p n

variable {k c p n : ℕ} {X : Type}
abbrev Marks (c p : ℕ) (X : Type) := Fin c × X → Fin p → Bool

def Holds (R : Rel k X) (M : Marks c p X) :
    {n : ℕ} → FO k c p n → (Fin n → Fin c × X) → Prop
  | _, .eq i j, a => a i = a j
  | _, .origin i j, a => (a i).2 = (a j).2
  | _, .tag i t, a => (a i).1 = t
  | _, .mark i b, a => M (a i) b = true
  | _, .atom v, a => R (fun i => (a (v i)).2)
  | _, .neg f, a => ¬ Holds R M f a
  | _, .conj f g, a => Holds R M f a ∧ Holds R M g a
  | _, .ex f, a => ∃ x, Holds R M f (Fin.cons x a)

def Automorphism (R : Rel k X) (e : Equiv.Perm X) : Prop :=
  ∀ t, R (e ∘ t) ↔ R t

def LiftCopy (c : ℕ) (e : Equiv.Perm X) : Equiv.Perm (Fin c × X) :=
  (Equiv.refl _).prodCongr e

theorem holds_invariant {R : Rel k X} {M : Marks c p X} (e : Equiv.Perm X)
    (hr : Automorphism R e) (hm : ∀ x, M (LiftCopy c e x) = M x)
    (f : FO k c p n) (a : Fin n → Fin c × X) :
    Holds R M f (LiftCopy c e ∘ a) ↔ Holds R M f a := by
  induction f with
  | eq i j => exact (LiftCopy c e).injective.eq_iff
  | origin i j => exact e.injective.eq_iff
  | tag => exact Iff.rfl
  | mark i b => exact iff_of_eq (congrArg (fun v : Fin p → Bool => v b = true) (hm (a i)))
  | atom v => exact hr (fun i => (a (v i)).2)
  | neg _ ih => exact not_congr (ih a)
  | conj _ _ ih ig => exact and_congr (ih a) (ig a)
  | ex f ih =>
    have go (x : Fin c × X) :
        Holds R M f (Fin.cons (LiftCopy c e x) (LiftCopy c e ∘ a)) ↔
        Holds R M f (Fin.cons x a) := by
      have E : Fin.cons (LiftCopy c e x) (LiftCopy c e ∘ a) =
          LiftCopy c e ∘ Fin.cons x a := by
        funext i
        cases i using Fin.cases <;> simp
      rw [E]
      exact ih _
    rw [Holds,Holds]
    constructor
    · rintro ⟨y,h⟩
      obtain ⟨x,rfl⟩ := (LiftCopy c e).surjective y
      exact ⟨x,(go x).mp h⟩
    · rintro ⟨x,h⟩
      exact ⟨_,(go x).mpr h⟩

def Test (R : Rel k X) (M : Marks c p X) (f : FO k c p 2) (x y : Fin c × X) : Prop :=
  Holds R M f (Fin.cons x (Fin.cons y Fin.elim0))

def Half (n : ℕ) : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Prop
  | .inl i, .inr j => i ≤ j
  | .inr j, .inl i => i ≤ j
  | _, _ => False

/-- The output domain and edge test give exactly a half-graph up to isomorphism. -/
def Produces (K : Family k) (dom : FO k c p 1) (edge : FO k c p 2) (n : ℕ) : Prop :=
  ∃ (X : Type) (_ : Finite X) (R : Rel k X) (_ : K X R) (M : Marks c p X),
  ∃ e : (Fin n ⊕ Fin n) ≃ {x // Holds R M dom (fun _ => x)},
    ∀ i j, Test R M edge (e i).val (e j).val ↔ Half n i j

def MonadicallyStable (K : Family k) : Prop :=
  ∀ c p, 0 < c → ∀ (dom : FO k c p 1) (edge : FO k c p 2), ¬ ∀ n, Produces K dom edge n

/-- A bounded coloring for which every within-color transposition is an automorphism. -/
def Symmetry (K : Family k) (C : Type) : Prop :=
  ∀ (X : Type) [Finite X] (R : Rel k X), K X R → ∃ col : X → C,
    ∀ e : Equiv.Perm X, (∀ x, col (e x) = col x) → Automorphism R e

theorem four_equal {C : Type} [Fintype C] (a : Fin n → C)
    (h : Fintype.card C * 3 < n) :
    ∃ i j l r, i < j ∧ j < l ∧ l < r ∧ a i = a j ∧ a j = a l ∧ a l = a r := by
  classical
  obtain ⟨u,hu⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card a (by simpa using h :
    Fintype.card C * 3 < Fintype.card (Fin n))
  let s := Finset.univ.filter (fun i => a i = u)
  have hs : 4 ≤ s.card := hu
  let b : Fin 4 ↪o Fin n := (Fin.castLEOrderEmb hs).trans (s.orderEmbOfFin rfl)
  have hb (i : Fin 4) : a (b i) = u :=
    (Finset.mem_filter.mp (s.orderEmbOfFin_mem rfl (Fin.castLE hs i))).2
  exact ⟨b 0,b 1,b 2,b 3,b.strictMono (by decide),b.strictMono (by decide),
    b.strictMono (by decide),(hb 0).trans (hb 1).symm,(hb 1).trans (hb 2).symm,
    (hb 2).trans (hb 3).symm⟩

theorem ladder_injective {A B : Type*} {D : A → B → Prop} {a : Fin n → A} {b : Fin n → B}
    (h : ∀ i j, D (a i) (b j) ↔ i ≤ j) : Function.Injective a := by
  intro i j e
  exact le_antisymm ((h i j).mp (e.symm ▸ (h j j).mpr le_rfl : D (a i) (b j)))
    ((h j i).mp (by rw [← e]; exact (h i i).mpr le_rfl))

theorem swap_color {C : Type} [DecidableEq X] (u : X → C) {x y : X} (e : u x = u y)
    (z : X) : u (Equiv.swap x y z) = u z := by
  by_cases a : z = x
  · rw [a,Equiv.swap_apply_left,e]
  by_cases b : z = y
  · rw [b,Equiv.swap_apply_right,e]
  rw [Equiv.swap_apply_of_ne_of_ne a b]

theorem symmetry_stable {K : Family k} {C : Type} [Fintype C]
    (hs : Symmetry K C) : MonadicallyStable K := by
  classical
  intro c p _ dom edge all
  let B := Fin c × C × (Fin c → Fin p → Bool)
  let N := Fintype.card B * 3 + 1
  obtain ⟨X,hX,R,hR,M,e,he⟩ := all N
  let a := fun i => (e (.inl i)).val
  let b := fun i => (e (.inr i)).val
  have h (i j : Fin N) : Test R M edge (a i) (b j) ↔ i ≤ j := he _ _
  obtain ⟨col,auto⟩ := hs X R hR
  let u := fun x => (col x, fun t => M (t,x))
  let v : Fin N → B := fun i => ((a i).1, u (a i).2)
  obtain ⟨i,j,l,r,hij,hjl,hlr,ij,jl,lr⟩ := four_equal v (Nat.lt_succ_self _)
  have diff (s t : Fin N) (lt : s < t) (eq : v s = v t) : (a s).2 ≠ (a t).2 :=
    fun d => lt.ne (ladder_injective h (Prod.ext (congrArg (fun x : B => x.1) eq) d))
  have first : ∃ s, s ≤ j ∧ (a s).2 ≠ (b j).2 ∧ v s = v j := by
    by_cases t : (a i).2 = (b j).2
    · exact ⟨j,le_rfl,fun g => diff i j hij ij (t.trans g.symm),rfl⟩
    exact ⟨i,hij.le,t,ij⟩
  have last : ∃ s, j < s ∧ (a s).2 ≠ (b j).2 ∧ v j = v s := by
    by_cases t : (a l).2 = (b j).2
    · exact ⟨r,hjl.trans hlr,fun g => diff l r hlr lr (t.trans g.symm),jl.trans lr⟩
    exact ⟨l,hjl,t,jl⟩
  obtain ⟨s,ls,ds,es⟩ := first
  obtain ⟨t,lt,dt,et⟩ := last
  let g := Equiv.swap (a s).2 (a t).2
  have gu : ∀ x, u (g x) = u x := swap_color u (congrArg Prod.snd (es.trans et))
  have gr := auto g (fun x => congrArg Prod.fst (gu x))
  have gm : ∀ x, M (LiftCopy c g x) = M x :=
    fun x => congrFun (congrArg Prod.snd (gu x.2)) x.1
  have ga : LiftCopy c g (a s) = a t :=
    Prod.ext (congrArg (fun x : B => x.1) (es.trans et)) (Equiv.swap_apply_left _ _)
  have gb : LiftCopy c g (b j) = b j :=
    Prod.ext rfl (Equiv.swap_apply_of_ne_of_ne ds.symm dt.symm)
  have E : LiftCopy c g ∘ Fin.cons (a s) (Fin.cons (b j) Fin.elim0) =
      Fin.cons (a t) (Fin.cons (b j) Fin.elim0) := by
    funext z
    cases z using Fin.cases with
    | zero => exact ga
    | succ z =>
      cases z using Fin.cases with
      | zero => exact gb
      | succ z => exact z.elim0
  have eq := holds_invariant g gr gm edge (Fin.cons (a s) (Fin.cons (b j) Fin.elim0))
  rw [E] at eq
  exact lt.not_ge ((h t j).mp (eq.mpr ((h s j).mpr ls)))

end SparseFO
