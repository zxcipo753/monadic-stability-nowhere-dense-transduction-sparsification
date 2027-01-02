module
public import SparseFO.Draws

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X J A : Type} {D : StructureOn L X} {M : Set X}
  {P : A → Ultrafilter X} {Q : Ultrafilter (A → X)} {n : ℕ}

def OrderedMean (X : Type) : (n : ℕ) → (Fin n → Ultrafilter X) → ((Fin n → X) → Prop) → Prop
  | 0,_,R => R Fin.elim0
  | n+1,p,R => Mean (p 0) (fun x => OrderedMean X n (p ∘ Fin.succ) (fun y => R (Fin.cons x y)))

theorem ordered_constant (p : Ultrafilter X) (n : ℕ) (R : (Fin n → X) → Prop) :
    OrderedMean X n (fun _ => p) R ↔ PowerMean p n R := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [OrderedMean,PowerMean]
    exact mean_congr p fun _ => ih _

theorem draw_block [Finite J] (stable : StableTests D) (base : ∀ i, Mean (P i) (· ∈ M))
    (sample : ∀ i, Resamples D M P Q i) (f : Fin n → A) (g : J → A)
    (inj : Function.Injective f) (sep : ∀ i j, f i ≠ g j)
    {R : (Fin n → X) → (J → X) → Prop} (h : BinaryOver D M R) :
    Mean Q (fun v => R (v ∘ f) (v ∘ g)) ↔
      OrderedMean X n (P ∘ f) (fun x => Mean Q (fun v => R x (v ∘ g))) := by
  induction n with
  | zero =>
    have same (v : A → X) : v ∘ f = Fin.elim0 := funext fun i => i.elim0
    rw [OrderedMean]
    simp only [same]
  | succ n ih =>
    have fin : FiniteTest D M (fun v => R (v ∘ f) (v ∘ g)) :=
      finite_test h (Sum.elim f g)
    rw [resample_outer stable (sample (f 0)) fin,OrderedMean]
    apply eventually_congr
    apply Eventually.mono (base (f 0))
    intro x hx
    let u := f ∘ Fin.succ
    have head (v : A → X) : Function.update v (f 0) x ∘ f = Fin.cons x (v ∘ u) := by
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simp [u,Function.update_of_ne (inj.ne (Fin.succ_ne_zero i))]
    have tail (v : A → X) : Function.update v (f 0) x ∘ g = v ∘ g :=
      funext fun j => Function.update_of_ne (sep 0 j).symm _ _
    let σ : Fin (n+1) ⊕ J → Unit ⊕ (Fin n ⊕ J) :=
      Sum.elim (Fin.cases (.inl ()) fun i => .inr (.inl i)) fun j => .inr (.inr j)
    have over : BinaryOver D M (fun y z => R (Fin.cons x y) z) := by
      apply over_congr (over_fix h σ (a := Point x) (fun _ => hx))
      intro v
      have same : (Sum.elim (Point x) v ∘ σ) ∘ Sum.inl = Fin.cons x (v ∘ Sum.inl) := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [same]
      rfl
    simp only [head,tail]
    exact ih u (inj.comp (Fin.succ_injective _)) (fun i => sep i.succ) over

theorem ordered_draws (stable : StableTests D) (base : ∀ i, Mean (P i) (· ∈ M))
    (sample : ∀ i, Resamples D M P Q i) (f : Fin n → A) (inj : Function.Injective f)
    {R : (Fin n → X) → Prop} (h : Over D M R) :
    Mean Q (fun v => R (v ∘ f)) ↔ OrderedMean X n (P ∘ f) R := by
  simpa only [mean_const] using draw_block stable base sample f (Empty.elim : Empty → A)
    inj (fun _ j => j.elim) (R := fun x _ => R x) (over_pre h Sum.inl)

theorem two_blocks {m : ℕ} (stable : StableTests D) (base : ∀ i, Mean (P i) (· ∈ M))
    (sample : ∀ i, Resamples D M P Q i) (f : Fin n → A) (g : Fin m → A)
    (inj : Function.Injective f) (inj' : Function.Injective g) (sep : ∀ i j, f i ≠ g j)
    {R : (Fin n → X) → (Fin m → X) → Prop} (h : BinaryOver D M R) :
    Mean Q (fun v => R (v ∘ f) (v ∘ g)) ↔
      OrderedMean X n (P ∘ f) (fun x => OrderedMean X m (P ∘ g) (R x)) := by
  rw [draw_block stable base sample f g inj sep h]
  have congr (k) (p : Fin k → Ultrafilter X) (b : ∀ i, Mean (p i) (· ∈ M))
      (F G : (Fin k → X) → Prop) (e : ∀ x, InBase M x → (F x ↔ G x)) :
      OrderedMean X k p F ↔ OrderedMean X k p G := by
    induction k with
    | zero => exact e _ (fun i => i.elim0)
    | succ k ih =>
      rw [OrderedMean,OrderedMean]
      apply eventually_congr
      exact Eventually.mono (b 0) fun x hx => ih _ (fun i => b i.succ) _ _
        (fun y hy => e _ (Fin.cases hx hy))
  exact congr _ _ (fun _ => base _) _ _ fun x hx =>
    ordered_draws stable base sample g inj' (R := R x) (over_fix h id hx)

abbrev StreamIndex := Bool × ℕ

def PairFilters (p q : Ultrafilter X) (i : StreamIndex) := if i.1 then q else p
def PairSeed (a b m : X) (i : StreamIndex) := if i.2 = 0 then if i.1 then b else a else m

def AtPositions (x y : X) (f : A → StreamIndex) (m : X) (j : A) :=
  PairSeed x y m (f j)

theorem positions_over {m : X} (hm : m ∈ M) (f : A → StreamIndex)
    {R : (A → X) → Prop} (h : Over D M R) :
    BinaryOver D M (fun a b : Unit → X => R (AtPositions (a ()) (b ()) f m)) := by
  let σ := fun j => if (f j).2 = 0 then
    if (f j).1 then Sum.inr (Sum.inr ()) else Sum.inr (Sum.inl ()) else Sum.inl ()
  apply over_congr (over_fix h σ (a := Point m) fun _ => hm)
  intro v
  apply iff_of_eq
  congr 1
  funext j
  simp only [Function.comp_apply,AtPositions,PairSeed,σ]
  split_ifs <;> rfl

theorem anchored_draws (stable : StableTests D) {a b m : X} (hm : m ∈ M)
    {p q : Ultrafilter (Unit → X)} (hp : Traces D M (Point a) p) (hq : Traces D M (Point b) q)
    (prod : ProductType D M (Point a) (Point b) p q) :
    ∃ Q : Ultrafilter (StreamIndex → X), Mean Q (fun v => v (false,0) = a ∧ v (true,0) = b) ∧
      ∀ i, Resamples D M (PairFilters (p.map (· ())) (q.map (· ()))) Q i := by
  let P := PairFilters (p.map (· ())) (q.map (· ()))
  have base (i) : Mean (P i) (· ∈ M) := by
    rcases i with ⟨_|_,j⟩ <;> simp only [P,PairFilters,Bool.false_eq_true,↓reduceIte,
      Mean,Ultrafilter.coe_map,eventually_map]
    · exact hp.1.mono fun _ hx => hx ()
    exact hq.1.mono fun _ hx => hx ()
  let fixed := {i : StreamIndex | i.2 = 0}
  have good : ∀ i ∈ fixed, Resamples D M P (pure (PairSeed a b m)) i := by
    rintro ⟨c,j⟩ (rfl : j = 0) R ⟨n,f,S,hs,e⟩
    let H := fun x y : Unit → X => S (AtPositions (x ()) (y ()) f m)
    have hh : BinaryOver D M H := positions_over hm f hs
    have left := (prod _ hh).trans (product_inner hp hq hh)
    obtain ⟨_,ban⟩ := stable _ _ H (over_top hh)
    have right := (prod _ hh).trans ((limits_commute ban p q).trans
      (product_inner hq hp (binary_flip hh)))
    let _ : DecidableEq StreamIndex := fun _ _ => Classical.propDecidable _
    have u (x : X) : Function.update (PairSeed a b m) (false,0) x = PairSeed x b m := by
      funext i
      rcases i with ⟨_|_,_|j⟩ <;> simp [PairSeed,Function.update]
    have v (x : X) : Function.update (PairSeed a b m) (true,0) x = PairSeed a x m := by
      funext i
      rcases i with ⟨_|_,_|j⟩ <;> simp [PairSeed,Function.update]
    cases c <;> simp only [P,PairFilters,Bool.false_eq_true,↓reduceIte,Mean,Ultrafilter.coe_map,
      eventually_map,Ultrafilter.coe_pure,eventually_pure,e]
    · apply left.trans
      apply mean_congr
      intro z
      exact iff_of_eq (congrArg (fun b => S (b ∘ f)) (u (z ())).symm)
    apply right.trans
    apply mean_congr
    intro z
    exact iff_of_eq (congrArg (fun b => S (b ∘ f)) (v (z ())).symm)
  obtain ⟨Q,h,s⟩ := all_draws stable base _ fixed good
  exact ⟨Q,Eventually.mono h fun _ g => ⟨g (false,0) rfl,g (true,0) rfl⟩,s⟩

end SparseFO
