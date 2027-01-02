module
public import SparseFO.Probes
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.PiLex

@[expose] public section
namespace SparseFO

variable {k n m : ℕ} {A O X : Type}

/-- Moving the discrepancy between two permutations of lists costs nothing
at an unqueried position. The permutation fixes every previously read index. -/
theorem hidden_index (a b : Fin m → A) (i : Fin m) (same : ∀ j, j ≠ i → a j = b j)
    (t : Protocol (Fin m) A O) (s : Finset (Fin m)) (hi : i ∉ s)
    (diff : ∀ e : Equiv.Perm (Fin m), (∀ j ∈ s, e j = j) →
      Result (a ∘ e) t ≠ Result (b ∘ e) t) :
    ∃ e : Equiv.Perm (Fin m), (∀ j ∈ s, e j = j) ∧ m ≤ s.card + Cost (a ∘ e) t := by
  induction t generalizing a b i s with
  | out o => exact False.elim (diff (Equiv.refl _) (fun _ _ => rfl) rfl)
  | ask q f ih =>
    by_cases short : (insert q s).card < m
    · obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := insert q s) (t := Finset.univ) (by simpa using short)
      rw [Finset.mem_insert,not_or] at hj
      let u := Equiv.swap i j
      have fix (x) (hx : x ∈ s) : u x = x :=
        Equiv.swap_apply_of_ne_of_ne (fun e => hi (e ▸ hx)) (fun e => hj.2 (e ▸ hx))
      have eq (x) (hx : x ≠ j) : (a ∘ u) x = (b ∘ u) x :=
        same _ (fun e => hx (u.injective (e.trans (Equiv.swap_apply_right i j).symm)))
      have next (v : Equiv.Perm (Fin m)) (hv : ∀ x ∈ insert q s, v x = x) :
          Result ((a ∘ u) ∘ v) (f ((a ∘ u) q)) ≠ Result ((b ∘ u) ∘ v) (f ((a ∘ u) q)) := by
        have hn := diff (v.trans u) (fun x hx => by
          simp only [Equiv.trans_apply,hv x (Finset.mem_insert_of_mem hx),fix x hx])
        simp only [Result,Function.comp_apply,Equiv.trans_apply,hv q (Finset.mem_insert_self _ _)] at hn
        have e : a (u q) = b (u q) := eq q (Ne.symm hj.1)
        rw [← e] at hn
        exact hn
      obtain ⟨v,hv,bound⟩ := ih ((a ∘ u) q) _ _ j eq (insert q s)
        (by simp [hj.1,hj.2]) next
      refine ⟨v.trans u,fun x hx => ?_,?_⟩
      · simp only [Equiv.trans_apply,hv x (Finset.mem_insert_of_mem hx),fix x hx]
      rw [Cost]
      have e : (a ∘ (v.trans u)) q = (a ∘ u) q := by
        simp only [Function.comp_apply,Equiv.trans_apply,hv q (Finset.mem_insert_self _ _)]
      rw [e]
      change m ≤ s.card + (Cost ((a ∘ u) ∘ v) (f ((a ∘ u) q)) + 1)
      have := Finset.card_insert_le q s
      omega
    · refine ⟨Equiv.refl _,fun _ _ => rfl,?_⟩
      rw [Cost]
      have := Finset.card_insert_le q s
      omega

def Listed (a : Fin m → Tuple k n) : Rel k (Fin n) := fun t => ∃ i, a i = t

theorem reorder (a : Fin m → Tuple k n) (e : Equiv.Perm (Fin m)) :
    Listed (a ∘ e) = Listed a := by
  funext t
  apply propext
  constructor
  · rintro ⟨i,h⟩
    exact ⟨e i,h⟩
  · rintro ⟨i,h⟩
    exact ⟨e.symm i,by simp [h]⟩

def Diag (t : Fin k → X) := ∀ i j, t i = t j
def ComparableDiag (R : Rel k X) := (∀ t, R t → Diag t) ∨ (∀ t, Diag t → R t)

theorem diag_equiv (e : Equiv.Perm X) (t : Fin k → X) : Diag (e ∘ t) ↔ Diag t :=
  ⟨fun h i j => e.injective (h i j), fun h i j => congrArg e (h i j)⟩

theorem comparable_iso {R S : Rel k X} (h : Recovers R S) :
    ComparableDiag R ↔ ComparableDiag S := by
  obtain ⟨e,h⟩ := h
  have g (t : Fin k → X) : R (e.symm ∘ t) ↔ S t := by
    rw [h]
    simp [Function.comp_def]
  constructor
  · rintro (a|a)
    · exact .inl fun t ht => (diag_equiv e.symm t).mp (a _ ((g t).mpr ht))
    · exact .inr fun t ht => (g t).mp (a _ ((diag_equiv e.symm t).mpr ht))
  · rintro (a|a)
    · exact .inl fun t ht => (diag_equiv e t).mp (a _ ((h t).mp ht))
    · exact .inr fun t ht => (h t).mpr (a _ ((diag_equiv e t).mpr ht))

/-- A finite palette. Each of the four vectors has k unary bits. -/
abbrev Dye (k : ℕ) := Bool × Bool × (Fin k → Bool × Bool × Bool × Bool)
abbrev Painting (k : ℕ) (X : Type) := X → Dye k

/-- A fixed quantifier-free decoder, with finite conjunctions and disjunctions
over coordinate indices. Flags are read from the entire tuple. -/
def PaintDecode (u : Painting k X) (t : Fin k → X) : Prop :=
  let d := ∀ i, (u (t i)).1 = true
  let v := ∀ i, (u (t i)).2.1 = true
  let l := ∃ i, (∀ j, j < i → ((u (t j)).2.2 j).1 = true) ∧ ((u (t i)).2.2 i).2.1 = true
  let a := ∀ i, ((u (t i)).2.2 i).2.2.1 = true
  let b := ∀ i, ((u (t i)).2.2 i).2.2.2 = true
  let base := (Diag t ∧ ¬ d) ∨ ((Diag t ↔ d) ∧ l)
  (base ∧ ¬ (v ∧ a)) ∨ (v ∧ b)

def Painted : Family k := fun X R => ∃ u : Painting k X, ∀ t, R t ↔ PaintDecode u t

theorem painted_stable (k : ℕ) : MonadicallyStable (Painted (k := k)) := by
  apply symmetry_stable (C := Dye k)
  rintro X _ R ⟨u,h⟩
  refine ⟨u,fun e g t => ?_⟩
  rw [h,h]
  simp only [PaintDecode,diag_equiv,Function.comp_apply,g]

noncomputable def groupKey (t : Tuple k n) : ℕ := by
  classical
  exact if Diag t then 0 else 1

noncomputable def Key (t : Tuple k n) : Lex (ℕ × Lex (Tuple k n)) :=
  toLex (groupKey t,toLex t)

theorem key_less (t a : Tuple k n) :
    Key t < Key a ↔ (Diag t ∧ ¬ Diag a) ∨
    ((Diag t ↔ Diag a) ∧ ∃ i, (∀ j, j < i → t j = a j) ∧ t i < a i) := by
  rw [Key,Key,Prod.Lex.toLex_lt_toLex]
  change groupKey t < groupKey a ∨ groupKey t = groupKey a ∧
    (∃ i, (∀ j, j < i → t j = a j) ∧ t i < a i) ↔ _
  by_cases ht : Diag t <;> by_cases ha : Diag a <;> simp [groupKey,ht,ha]

theorem paint_cut (hk : 2 ≤ k) (cut a b : Tuple k n) (v : Bool) (R : Rel k (Fin n))
    (h : ∀ t, R t ↔ (Key t < Key cut ∧ ¬ (v = true ∧ t = a)) ∨ (v = true ∧ t = b)) :
    Painted _ R := by
  classical
  let u : Painting k (Fin n) := fun x => (decide (Diag cut),v,fun i =>
    (decide (x = cut i),decide (x < cut i),decide (x = a i),decide (x = b i)))
  have quant (P : Prop) : (∀ _ : Fin k, P) ↔ P :=
    ⟨fun z => z ⟨0,by omega⟩,fun z _ => z⟩
  refine ⟨u,fun t => ?_⟩
  rw [h,key_less]
  simp only [PaintDecode,u,decide_eq_true_eq,quant,funext_iff]

structure Entry (k n : ℕ) where
  point : Tuple k n

theorem ordered_tuples (k n : ℕ) :
    ∃ f : Fin (n^k) ≃ Tuple k n, ∀ i j, Key (f i) < Key (f j) ↔ i < j := by
  classical
  have inj : Function.Injective (Key (k := k) (n := n)) := by
    intro a b e
    exact congrArg (fun v : Lex (ℕ × Lex (Tuple k n)) => ofLex (ofLex v).2) e
  let g : Entry k n ≃ Tuple k n := ⟨Entry.point,Entry.mk,fun _ => rfl,fun _ => rfl⟩
  let : Fintype (Entry k n) := Fintype.ofEquiv _ g.symm
  let : LinearOrder (Entry k n) := LinearOrder.lift' (Key ∘ g) (inj.comp g.injective)
  let s := (Finset.univ : Finset (Entry k n))
  have hs : s.card = n^k := by rw [Finset.card_univ,Fintype.card_congr g]; simp [Tuple]
  let b := s.orderIsoOfFin hs
  let e : ↥s ≃ Entry k n := ⟨Subtype.val,fun x => ⟨x,Finset.mem_univ x⟩,fun _ => rfl,fun _ => rfl⟩
  refine ⟨(b.toEquiv.trans e).trans g,fun i j => ?_⟩
  change b i < b j ↔ i < j
  exact b.lt_iff_lt

def HardPair (K : Family k) (n m : ℕ) : Prop :=
  ∃ a b : Fin m → Tuple k n, Function.Injective a ∧ Function.Injective b ∧
    K _ (Listed a) ∧ K _ (Listed b) ∧ ComparableDiag (Listed a) ∧
    ¬ ComparableDiag (Listed b) ∧ ∃ i, ∀ j, j ≠ i → a j = b j

end SparseFO
