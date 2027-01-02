module
public import SparseFO.Logic
public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace SparseFO

/-- Deterministic adaptive decision trees. One internal node costs one probe. -/
inductive Protocol (Q A O : Type) where
  | out : O → Protocol Q A O
  | ask : Q → (A → Protocol Q A O) → Protocol Q A O

variable {Q A O : Type}

def Result (x : Q → A) : Protocol Q A O → O
  | .out o => o
  | .ask i f => Result x (f (x i))

def Cost (x : Q → A) : Protocol Q A O → ℕ
  | .out _ => 0
  | .ask i f => Cost x (f (x i)) + 1

def Scan [DecidableEq Q] (finish : (Q → A) → O) : List Q → (Q → A) → Protocol Q A O
  | [], a => .out (finish a)
  | i::l, a => .ask i (fun b => Scan finish l (Function.update a i b))

theorem scan_correct [DecidableEq Q] (finish : (Q → A) → O) (x : Q → A)
    (l : List Q) (a : Q → A) (h : ∀ i, i ∉ l → a i = x i) :
    Result x (Scan finish l a) = finish x ∧ Cost x (Scan finish l a) = l.length := by
  induction l generalizing a with
  | nil =>
    have e : a = x := funext fun i => h i (by simp)
    subst a
    exact ⟨rfl,rfl⟩
  | cons i l ih =>
    have g : ∀ j, j ∉ l → Function.update a i (x i) j = x j := by
      intro j hj
      by_cases e : j = i
      · simp [e]
      · simp [e,h j (by simp [e,hj])]
    obtain ⟨r,b⟩ := ih _ g
    exact ⟨r,congrArg Nat.succ b⟩

theorem full_scan [Fintype Q] [Nonempty A] (finish : (Q → A) → O) :
    ∃ t : Protocol Q A O, ∀ x, Result x t = finish x ∧ Cost x t = Fintype.card Q := by
  classical
  obtain ⟨a⟩ := ‹Nonempty A›
  refine ⟨Scan finish Finset.univ.toList (fun _ => a),fun x => ?_⟩
  simpa only [Finset.length_toList,Finset.card_univ] using
    scan_correct finish x Finset.univ.toList (fun _ => a) (by simp)

theorem covered_bits {I : Type} [Fintype I] (x : Q → A) (y : I → Q → A)
    (b : ℕ) (foot : Q → Finset I) (size : ∀ q, (foot q).card ≤ b)
    (same : ∀ i q, i ∉ foot q → y i q = x q) (t : Protocol Q A O)
    (diff : ∀ i, Result (y i) t ≠ Result x t) : Fintype.card I ≤ b * Cost x t := by
  classical
  have hit : ∃ s : Finset I, s.card ≤ b * Cost x t ∧
      ∀ i, i ∉ s → Result (y i) t = Result x t := by
    clear diff
    induction t with
    | out o => exact ⟨∅,by simp,fun _ _ => rfl⟩
    | ask q f ih =>
      obtain ⟨s,hs,eq⟩ := ih (x q)
      refine ⟨s ∪ foot q,?_,?_⟩
      · rw [Cost,Nat.mul_succ]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs (size q))
      intro i hi
      rw [Finset.mem_union,not_or] at hi
      rw [Result,Result,same i q hi.2]
      exact eq i hi.1
  obtain ⟨s,hs,h⟩ := hit
  have e : s = Finset.univ := Finset.eq_univ_of_forall fun i =>
    Classical.byContradiction fun a => diff i (h i a)
  simpa [e] using hs

abbrev Tuple (k n : ℕ) := Fin k → Fin n
variable {k n : ℕ} {X : Type}

/-- Recovery up to isomorphism on a universe of the prescribed size. -/
def Recovers (R S : Rel k X) := ∃ e : Equiv.Perm X, ∀ t, R t ↔ S (e ∘ t)

def Single : Family k := fun _ R => (∀ t, ¬ R t) ∨ ∃ a, ∀ t, R t ↔ t = a

theorem single_stable (k : ℕ) : MonadicallyStable (Single (k := k)) := by
  classical
  apply symmetry_stable (C := Fin k → Bool)
  intro X _ R h
  rcases h with h|⟨a,h⟩
  · exact ⟨fun _ _ => false,fun _ _ _ => iff_of_false (h _) (h _)⟩
  refine ⟨fun x i => decide (x = a i),fun e g t => ?_⟩
  have fix (i : Fin k) : e (a i) = a i := by
    simpa using congrFun (g (a i)) i
  rw [h,h]
  constructor
  · exact fun eq => funext fun i => e.injective ((congrFun eq i).trans (fix i).symm)
  · rintro rfl
    exact funext fix

def Table (x : Tuple k n → Bool) : Rel k (Fin n) := fun t => x t = true

/-- The host has n isolated points. Mark i picks out the i-th role.
The decoder is the conjunction of the k unary atoms, also for repeated entries. -/
abbrev Roles (k n : ℕ) := Fin k → Fin n → Bool

def DecodeRoles (m : Roles k n) : Rel k (Fin n) := fun a => ∀ i, m i (a i) = true

def roleMarks (x : Tuple k n → Bool) : Roles k n :=
  fun i v => decide (∃ t, x t = true ∧ t i = v)

theorem roles_correct (hk : 2 ≤ k) (x : Tuple k n → Bool) (h : Single _ (Table x)) :
    Recovers (Table x) (DecodeRoles (roleMarks x)) := by
  refine ⟨Equiv.refl _,fun t => ?_⟩
  change x t = true ↔ ∀ i, decide (∃ u, x u = true ∧ u i = t i) = true
  simp only [decide_eq_true_eq]
  refine ⟨fun a i => ⟨t,a,rfl⟩,?_⟩
  intro g
  rcases h with h|⟨a,h⟩
  · obtain ⟨u,hu,_⟩ := g ⟨0,by omega⟩
    exact False.elim (h u hu)
  · apply (h t).mpr
    funext i
    obtain ⟨u,hu,e⟩ := g i
    exact e.symm.trans (congrFun ((h u).mp hu) i)

theorem dense_upper (hk : 2 ≤ k) (n : ℕ) :
    ∃ t : Protocol (Tuple k n) Bool (Roles k n), ∀ x, Single _ (Table x) →
      Recovers (Table x) (DecodeRoles (Result x t)) ∧ Cost x t = n^k := by
  obtain ⟨t,h⟩ := full_scan (roleMarks (k := k) (n := n))
  refine ⟨t,fun x hx => ?_⟩
  rw [(h x).1]
  exact ⟨roles_correct hk x hx,by simpa [Tuple,Fintype.card_fun] using (h x).2⟩

def EmptyBits (k n : ℕ) : Tuple k n → Bool := fun _ => false
def FlipBit (a : Tuple k n) : Tuple k n → Bool := fun t => decide (t = a)

theorem dense_separate (dec : O → Rel k (Fin n)) (output : (Tuple k n → Bool) → O)
    (correct : ∀ x, Single _ (Table x) → Recovers (Table x) (dec (output x))) (a : Tuple k n) :
    output (FlipBit a) ≠ output (EmptyBits k n) := by
  intro eq
  obtain ⟨u,hu⟩ := correct (EmptyBits k n) (.inl (fun _ => Bool.false_ne_true))
  obtain ⟨v,hv⟩ := correct (FlipBit a) (.inr ⟨a,fun _ => decide_eq_true_iff⟩)
  have yes := (hv a).mp (by simp [Table,FlipBit])
  rw [eq] at yes
  have no := (hu (u.symm ∘ v ∘ a)).mpr (by simpa [Function.comp_def] using yes)
  exact Bool.false_ne_true no

theorem dense_lower (dec : O → Rel k (Fin n)) (t : Protocol (Tuple k n) Bool O)
    (correct : ∀ x, Single _ (Table x) → Recovers (Table x) (dec (Result x t))) :
    n^k ≤ Cost (EmptyBits k n) t := by
  have d := dense_separate dec (fun x => Result x t) correct
  have h := covered_bits (EmptyBits k n) FlipBit 1 (fun q => {q}) (by simp)
    (fun i q ne => by simp [FlipBit,EmptyBits,Ne.symm (show i ≠ q by simpa using ne)]) t d
  simpa [Tuple,Fintype.card_fun] using h

/-- The oracle reveals only bits on the requested set. The inequality is
equivalent to the ceiling lower bound for positive b. -/
theorem dense_batch (dec : O → Rel k (Fin n)) {b : ℕ}
    (foot : Q → Finset (Tuple k n)) (size : ∀ q, (foot q).card ≤ b)
    (readBits : (Tuple k n → Bool) → Q → A)
    (locality : ∀ x y q, (∀ i ∈ foot q, x i = y i) → readBits x q = readBits y q)
    (t : Protocol Q A O)
    (correct : ∀ x, Single _ (Table x) → Recovers (Table x) (dec (Result (readBits x) t))) :
    n^k ≤ b * Cost (readBits (EmptyBits k n)) t := by
  have d := dense_separate dec (fun x => Result (readBits x) t) correct
  have h := covered_bits (readBits (EmptyBits k n)) (fun i => readBits (FlipBit i)) b foot size
    (fun i q ne => locality _ _ _ (fun j hj => by
      have g : j ≠ i := fun e => ne (e ▸ hj)
      simp [FlipBit,EmptyBits,g])) t d
  simpa [Tuple,Fintype.card_fun] using h

end SparseFO
