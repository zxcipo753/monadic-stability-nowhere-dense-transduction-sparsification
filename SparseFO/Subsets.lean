module
public import SparseFO.Thinning
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sort

@[expose] public section
open Filter
namespace SparseFO

abbrev TestSet := Σ n : ℕ, (Fin n → ℕ) → Prop

def FixHead (t : TestSet) (a : ℕ) : TestSet :=
  match t with
  | ⟨0,p⟩ => ⟨0,p⟩
  | ⟨n+1,p⟩ => ⟨n,fun v => p (Fin.cons a v)⟩

def Large (U : Ultrafilter ℕ) : (n : ℕ) → ((Fin n → ℕ) → Prop) → Prop
  | 0,p => p Fin.elim0
  | n+1,p => ∀ᶠ x in (U : Filter ℕ), Large U n (fun v => p (Fin.cons x v))

variable {U : Ultrafilter ℕ}

theorem large_head (t : TestSet) (h : Large U t.1 t.2) :
    ∀ᶠ a in (U : Filter ℕ), Large U (FixHead t a).1 (FixHead t a).2 := by
  obtain ⟨_|n,p⟩ := t
  · exact Eventually.of_forall fun _ => h
  · exact h

def AllPicks (t : TestSet) {m : ℕ} (v : Fin m → ℕ) :=
  ∀ e : Fin t.1 → Fin m, StrictMono e → t.2 (v ∘ e)

theorem picks_cons {m : ℕ} {v : Fin m → ℕ} {a : ℕ} (t : TestSet)
    (p : AllPicks t v) (q : AllPicks (FixHead t a) v) :
    AllPicks t (Fin.cons a v) := by
  obtain ⟨n,P⟩ := t
  change ∀ e : Fin n → Fin (m+1), StrictMono e → P (Fin.cons a v ∘ e)
  intro e he
  by_cases h : ∀ i, e i ≠ 0
  · let f := fun i => (e i).pred (h i)
    have eq : Fin.cons a v ∘ e = v ∘ f := by
      funext i
      exact (congrArg (Fin.cons a v) (Fin.succ_pred (e i) (h i)).symm).trans
        (Fin.cons_succ _ _ _)
    rw [eq]
    exact p f fun _ _ lt => Fin.pred_lt_pred_iff.mpr (he lt)
  push Not at h
  obtain ⟨i,hi⟩ := h
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have h0 : e 0 = 0 := le_antisymm (hi ▸ he.monotone (Fin.zero_le i)) (Fin.zero_le _)
    have pos (j : Fin n) : e j.succ ≠ 0 :=
      ne_of_gt (h0 ▸ he (Fin.succ_pos j))
    let f := fun j => (e j.succ).pred (pos j)
    have eq : Fin.cons a v ∘ e = Fin.cons a (v ∘ f) := by
      funext j
      cases j using Fin.cases with
      | zero => simp [h0]
      | succ j =>
        rw [Function.comp_apply, Fin.cons_succ]
        exact (congrArg (Fin.cons a v) (Fin.succ_pred _ (pos j)).symm).trans
          (Fin.cons_succ _ _ _)
    rw [eq]
    exact q f fun _ _ lt => Fin.pred_lt_pred_iff.mpr (he (Fin.succ_lt_succ_iff.mpr lt))

theorem select_picks (top : (U : Filter ℕ) ≤ atTop) (m : ℕ) {ι : Type} [Finite ι]
    (s : ι → TestSet) (h : ∀ i, Large U (s i).1 (s i).2) (b : ℕ) :
    ∃ v : Fin m → ℕ, StrictMono v ∧ (∀ i, b < v i) ∧ ∀ i, AllPicks (s i) v := by
  induction m generalizing ι b with
  | zero =>
    refine ⟨Fin.elim0,fun {i} => i.elim0,fun i => i.elim0,?_⟩
    intro i
    have hi := h i
    generalize s i = t at hi ⊢
    obtain ⟨_|n,P⟩ := t
    · intro e _
      have eq : Fin.elim0 ∘ e = (Fin.elim0 : Fin 0 → ℕ) := by funext j; exact j.elim0
      rw [eq]
      exact hi
    · exact fun e => (e 0).elim0
  | succ m ih =>
    obtain ⟨a,ha,good⟩ := (((eventually_gt_atTop b).filter_mono top).and
      (eventually_all.mpr fun i => large_head (s i) (h i))).exists
    let := Fintype.ofFinite ι
    obtain ⟨v,hv,up,p⟩ := ih (Sum.elim s (fun i => FixHead (s i) a))
      (Sum.rec h good) a
    refine ⟨Fin.cons a v,?_,Fin.cases ha (fun i => by simpa using ha.trans (up i)),
      fun i => picks_cons (s i) (p (.inl i)) (p (.inr i))⟩
    intro i j lt
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp at lt ⊢
    · exact up _
    · exact hv lt

theorem large_color (U : Ultrafilter ℕ) {C : Type} [Finite C] (n : ℕ)
    (f : (Fin n → ℕ) → C) : ∃ c, Large U n (fun v => f v = c) := by
  induction n with
  | zero => exact ⟨f Fin.elim0,rfl⟩
  | succ n ih =>
    simp only [Large]
    exact Ultrafilter.eventually_exists_iff.mp
      (Eventually.of_forall fun a => ih fun v => f (Fin.cons a v))

theorem slot_ramsey (C : Type) [Finite C] [Nonempty C] (n m : ℕ) :
    ∃ N : ℕ, ∀ f : (Fin n → Fin N) → C, ∃ v : Fin m → Fin N, StrictMono v ∧
      ∃ c, ∀ e : Fin n → Fin m, StrictMono e → f (v ∘ e) = c := by
  classical
  by_contra! h
  choose bad fail using h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have top : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let test (w : Fin n → ℕ) (N : ℕ) : C :=
    if h : ∀ i, w i < N then bad N (fun i => ⟨w i,h i⟩) else Classical.arbitrary C
  choose f hf using fun w => frequent_color U (test w)
  obtain ⟨c,hc⟩ := large_color U n f
  obtain ⟨v,mv,_,p⟩ := select_picks top m (fun _ : Unit => ⟨n,fun w => f w = c⟩) (fun _ => hc) 0
  have lt : ∀ᶠ N in (U : Filter ℕ), ∀ i, v i < N :=
    eventually_all.mpr fun i => (eventually_gt_atTop (v i)).filter_mono top
  have eq : ∀ᶠ N in (U : Filter ℕ), ∀ e : Fin n → Fin m, test (v ∘ e) N = f (v ∘ e) :=
    eventually_all.mpr fun e => hf _
  obtain ⟨N,hn,he⟩ := (lt.and eq).exists
  obtain ⟨e,me,ne⟩ := fail N (fun i => ⟨v i,hn i⟩) (fun _ _ hij => mv hij) c
  apply ne
  have q := (he e).trans (p () e me)
  rw [show test (v ∘ e) N = _ from dite_eq_left (show ∀ i, (v ∘ e) i < N from fun i => hn _)] at q
  exact q

theorem slot_product (C : Type) [Finite C] [Nonempty C] (a b c d : ℕ) :
    ∃ n m : ℕ, ∀ f : (Fin a → Fin n) → (Fin b → Fin m) → C,
      ∃ u : Fin c → Fin n, ∃ v : Fin d → Fin m, StrictMono u ∧ StrictMono v ∧
      ∃ k, ∀ (e : Fin a → Fin c) (g : Fin b → Fin d), StrictMono e → StrictMono g →
        f (u ∘ e) (v ∘ g) = k := by
  obtain ⟨n,hn⟩ := slot_ramsey C a c
  obtain ⟨m,hm⟩ := slot_ramsey ((Fin a → Fin n) → C) b d
  refine ⟨n,m,fun f => ?_⟩
  obtain ⟨v,mv,r,hr⟩ := hm (flip f)
  obtain ⟨u,mu,k,hk⟩ := hn r
  exact ⟨u,v,mu,mv,k,fun e g me mg => (congrFun (hr g mg) (u ∘ e)).trans (hk e me)⟩

end SparseFO
