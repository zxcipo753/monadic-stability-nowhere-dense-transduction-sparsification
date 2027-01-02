module
public import SparseFO.Role
public import SparseFO.Sampling

@[expose] public section
open scoped Classical
open Finset Filter
namespace SparseFO

variable {X Y : Type} {R : X → Y → Prop} {M : Set X} {s : ℕ → X} {k L n : ℕ}

/-- The iterated single-type limit on a list of length n. -/
def PowerMean (P : Ultrafilter X) : (n : ℕ) → ((Fin n → X) → Prop) → Prop
  | 0,T => T Fin.elim0
  | n+1,T => Mean P (fun x => PowerMean P n (fun v => T (Fin.cons x v)))

theorem power_sample {P : Ultrafilter X} (base : Mean P (· ∈ M))
    {T : (Fin n → X) → Prop} (large : PowerMean P n T) :
    ∃ a, InBase M a ∧ T a := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,large⟩
  | succ n ih =>
    rw [PowerMean] at large
    obtain ⟨x,hx,h⟩ := (Filter.Eventually.and base large).exists
    obtain ⟨v,hv,t⟩ := ih h
    exact ⟨Fin.cons x v,Fin.cases hx hv,t⟩

/-- A fragment of formulas on the object sort. A test quantifies one
tuple in the other roles, then checks a Boolean table on finitely many
relation instances. Row parameters are from the model. -/
inductive RowFormula (R : X → Y → Prop) (M : Set X) (I : Type) :
    ((I → X) → Prop) → Prop where
  | equal (a b : I) : RowFormula R M I (fun v => v a = v b)
  | neg {f} : RowFormula R M I f → RowFormula R M I (fun v => ¬ f v)
  | column {J : Type} [Finite J] (t : J → I ⊕ ↥M) (b : (J → Prop) → Prop) :
    RowFormula R M I (fun v => ∃ y, b (fun j => R (Sum.elim v Subtype.val (t j)) y))

/-- Only the restriction of the product type to RowFormula is required.
The second test uses concatenated disjoint blocks in the specified order. -/
structure ProductCopies (R : X → Y → Prop) (M : Set X) (s : ℕ → X)
    (P : Ultrafilter X) : Prop where
  base : Mean P (· ∈ M)
  free : ∀ x, ¬ Mean P (· = x)
  single : ∀ {n} (f : Fin n → ℕ), Function.Injective f →
    ∀ T, RowFormula R M (Fin n) T → (T (s ∘ f) ↔ PowerMean P n T)
  joint : ∀ {n} (f g : Fin n → ℕ), Function.Injective f → Function.Injective g →
    (∀ i j, f i ≠ g j) → ∀ T, RowFormula R M (Fin n ⊕ Fin n) T →
    (T (Sum.elim (s ∘ f) (s ∘ g)) ↔
      PowerMean P n fun a => PowerMean P n fun b => T (Sum.elim a b))

variable {P : Ultrafilter X}

theorem stream_distinct (d : ProductCopies R M s P) : Function.Injective s := by
  intro i j eq
  by_contra ne
  have h := (d.joint (fun _ : Fin 1 => i) (fun _ => j)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ _ => ne) _ (RowFormula.equal (I := Fin 1 ⊕ Fin 1) (Sum.inl 0) (Sum.inr 0))).mp eq
  simp only [PowerMean,Sum.elim_inl,Sum.elim_inr,Fin.cons_zero] at h
  obtain ⟨x,hx⟩ := Filter.Eventually.exists h
  exact d.free x (Filter.Eventually.mono hx fun _ e => e.symm)

def Rare (L : ℕ) (p : ℕ → Prop) := ∃ F : Finset ℕ, F.card ≤ L ∧ ∀ i, p i → i ∈ F

theorem many_indices {p : ℕ → Prop} (bad : ¬ Rare L p) (h : n ≤ L+1) :
    ∃ f : Fin n → ℕ, Function.Injective f ∧ ∀ i, p (f i) := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨f,hf,hp⟩ := ih (by omega)
    have sz : (univ.image f).card ≤ L := by
      rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin]
      omega
    have ex : ∃ j, p j ∧ j ∉ univ.image f := by
      by_contra! none
      exact bad ⟨_,sz,none⟩
    obtain ⟨j,hj,out⟩ := ex
    refine ⟨Fin.cons j f,?_,Fin.cases hj hp⟩
    intro u v e
    cases u using Fin.cases <;> cases v using Fin.cases
    · rfl
    · rename_i a
      exact (out (mem_image.mpr ⟨a,mem_univ a,e.symm⟩)).elim
    · rename_i a
      exact (out (mem_image.mpr ⟨a,mem_univ a,e⟩)).elim
    · exact congrArg Fin.succ (hf e)

theorem rare_count {p : ℕ → Prop} (small : Rare L p) (f : Fin k → ℕ)
    (inj : Function.Injective f) : (univ.filter fun i => p (f i)).card ≤ L := by
  obtain ⟨F,c,h⟩ := small
  rw [← card_image_of_injective _ inj]
  apply le_trans _ c
  apply card_le_card
  intro j hj
  obtain ⟨i,h,rfl⟩ := mem_image.mp hj
  exact ‹∀ i, p i → i ∈ F› _ (mem_filter.mp h).2

theorem stream_pattern (d : ProductCopies R M s P) (f : Fin n → ℕ)
    (hf : Function.Injective f) (y : Y) :
    ∃ z, ∀ i, R (s i.val) z ↔ R (s (f i)) y := by
  let b := fun v : Fin n → Prop => ∀ i, v i ↔ R (s (f i)) y
  have form := RowFormula.column (R := R) (M := M) (I := Fin n) (fun i => Sum.inl i) b
  exact (d.single (fun i : Fin n => i.val) Fin.val_injective _ form).mpr
    ((d.single f hf _ form).mp ⟨y,fun _ => Iff.rfl⟩)

theorem stream_dichotomy (d : ProductCopies R M s P) (low : ¬ Ladder R (L+1)) (y : Y) :
    Rare L (fun i => R (s i) y) ∨ Rare L (fun i => ¬ R (s i) y) := by
  by_contra! bad
  obtain ⟨a,ha,h⟩ := many_indices bad.1 le_rfl
  obtain ⟨b,hb,g⟩ := many_indices bad.2 le_rfl
  let f := fun (j i : Fin (L+1)) => if i ≤ j then a i else b i
  have inj (j) : Function.Injective (f j) := by
    intro u v e
    unfold f at e
    split at e <;> split at e
    · exact ha e
    · exact (g v (e ▸ h u)).elim
    · exact (g u (e.symm ▸ h v)).elim
    exact hb e
  choose z hz using fun j => stream_pattern d (f j) (inj j) y
  apply low
  refine ⟨fun i => s i.val,z,fun i j => (hz j i).trans ?_⟩
  by_cases t : i ≤ j <;> simp [f,t,h,g]

theorem rare_majority {v : ℕ → Prop} {b : Prop} (small : Rare L (fun i => v i ≠ b))
    (big : 2*L < k) (f : Fin k → ℕ) (inj : Function.Injective f) :
    Vote (v ∘ f) = b ∧ Regular L (v ∘ f) := by
  have cnt : (Errors (v ∘ f) b).card ≤ L := by
    obtain ⟨F,c,h⟩ := small
    rw [← card_image_of_injective _ inj]
    apply le_trans _ c
    apply card_le_card
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact h _ (mem_filter.mp hi).2
  have eq : Vote (v ∘ f) = b := by
    by_contra ne
    have sub : (univ.filter (fun i => (v ∘ f) i = Vote (v ∘ f))) ⊆ Errors (v ∘ f) b :=
      fun _ h => mem_filter.mpr ⟨mem_univ _,fun e => ne ((mem_filter.mp h).2.symm.trans e)⟩
    have := (card_le_card sub).trans cnt
    have := majority_side (v ∘ f)
    omega
  exact ⟨eq,show (Errors (v ∘ f) (Vote (v ∘ f))).card ≤ L by rwa [eq]⟩

theorem common_vote (d : ProductCopies R M s P) (low : ¬ Ladder R (L+1))
    (big : 2*L < k) (y : Y) : ∃ b : Prop, Rare L (fun i => R (s i) y ≠ b) ∧
      ∀ f : Fin k → ℕ, Function.Injective f →
        Vote (fun i => R (s (f i)) y) = b ∧ Regular L (fun i => R (s (f i)) y) := by
  suffices ex : ∃ b : Prop, Rare L (fun i => R (s i) y ≠ b) by
    obtain ⟨b,h⟩ := ex
    exact ⟨b,h,fun f inj => rare_majority (v := fun j => R (s j) y) h big f inj⟩
  rcases stream_dichotomy d low y with h|h
  · exact ⟨False,by simpa using h⟩
  exact ⟨True,by simpa using h⟩


theorem power_injective (base : Mean P (· ∈ M)) (free : ∀ x, ¬ Mean P (· = x))
    (F : Finset X) {T : (Fin n → X) → Prop} (large : PowerMean P n T) :
    ∃ a, InBase M a ∧ Function.Injective a ∧ (∀ i, a i ∉ F) ∧ T a := by
  induction n generalizing F with
  | zero =>
    exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,large⟩
  | succ n ih =>
    have avoid : ∀ᶠ x in (P : Filter X), ∀ y : ↥F, x ≠ y.val :=
      eventually_all.mpr (fun y => (mean_neg P _).mpr (free _))
    rw [PowerMean] at large
    obtain ⟨x,hx,hout,h⟩ := (Filter.Eventually.and base (avoid.and large)).exists
    obtain ⟨v,hv,iv,away,t⟩ := ih (insert x F) h
    refine ⟨Fin.cons x v,Fin.cases hx hv,?_,Fin.cases
      (show x ∉ F from fun m => hout ⟨x,m⟩ rfl)
      (fun i e => away i (mem_insert.mpr (Or.inr e))),t⟩
    intro i j eq
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact (away _ (mem_insert.mpr (Or.inl eq.symm))).elim
    · exact (away _ (mem_insert.mpr (Or.inl eq))).elim
    exact congrArg Fin.succ (iv eq)

def CompareVotes (L : ℕ) (v : Fin k ⊕ Fin k → Prop) :=
  Regular L (v ∘ Sum.inl) ∧ Vote (v ∘ Sum.inl) = Vote (v ∘ Sum.inr)

theorem base_presentation (d : ProductCopies R M s P) (low : ¬ Ladder R (L+1))
    (big : 2*L < k) : ∃ a : Fin k → X, InBase M a ∧ Function.Injective a ∧
      (∀ y, Regular L (fun i => R (a i) y)) ∧
      ∀ f : Fin k → ℕ, Function.Injective f → ∀ y,
        Vote (fun i => R (s (f i)) y) = Vote (fun i => R (a i) y) ∧
        Regular L (fun i => R (s (f i)) y) := by
  let I := Fin k ⊕ Fin k
  let f := fun i : Fin k => i.val
  let g := fun i : Fin k => k+i.val
  have hf : Function.Injective f := Fin.val_injective
  have hg : Function.Injective g := fun _ _ e => Fin.ext (Nat.add_left_cancel e)
  let b := fun v : I → Prop => ¬ CompareVotes L v
  have form := RowFormula.neg (RowFormula.column (R := R) (M := M)
    (I := I) (fun j : I => Sum.inl j) b)
  have large := (d.joint f g hf hg (by intro i j; unfold f g; omega) _ form).mp
  have first : ¬ ∃ y, b (fun j => R (Sum.elim (s ∘ f) (s ∘ g) j) y) := by
    rintro ⟨y,hy⟩
    obtain ⟨_,_,h⟩ := common_vote d low big y
    exact hy ⟨(h f hf).2,(h f hf).1.trans (h g hg).1.symm⟩
  obtain ⟨a,ma,ia,_,pa⟩ := power_injective d.base d.free ∅ (large first)
  let u := Sum.elim (fun i => Sum.inr (⟨a i,ma i⟩ : ↥M)) (fun j : Fin k => Sum.inl j)
  have form' := RowFormula.neg (RowFormula.column (R := R) (M := M) u b)
  have eq (v : Fin k → X) : Sum.elim v (Subtype.val : ↥M → X) ∘ u = Sum.elim a v := by
    funext j
    cases j <;> rfl
  have transfer (w : Fin k → ℕ) (hw : Function.Injective w) (y : Y) :
      Regular L (fun i => R (a i) y) ∧
        Vote (fun i => R (a i) y) = Vote (fun i => R (s (w i)) y) := by
    have res := d.single w hw _ form'
    change (¬ ∃ z, b (fun j => R ((Sum.elim (s ∘ w) (Subtype.val : ↥M → X) ∘ u) j) z)) ↔
      PowerMean P k (fun v => ¬ ∃ z, b (fun j =>
        R ((Sum.elim v (Subtype.val : ↥M → X) ∘ u) j) z)) at res
    simp only [eq] at res
    exact Classical.byContradiction fun no => res.mpr pa ⟨y,no⟩
  refine ⟨a,ma,ia,fun y => (transfer f hf y).1,fun w hw y => ⟨(transfer w hw y).2.symm,?_⟩⟩
  obtain ⟨_,_,h⟩ := common_vote d low big y
  exact (h w hw).2

theorem extend_indices (f : Fin n → ℕ) (hf : Function.Injective f) (le : n ≤ k) :
    ∃ g : Fin k → ℕ, Function.Injective g ∧ ∀ i, ∃ j, g j = f i := by
  induction le with
  | refl => exact ⟨f,hf,fun i => ⟨i,rfl⟩⟩
  | @step m le ih =>
    obtain ⟨g,hg,h⟩ := ih
    let x := (univ.image g).sup id + 1
    have diff (i) : g i ≠ x :=
      ne_of_lt (Nat.lt_succ_of_le (le_sup (f := id) (mem_image_of_mem g (mem_univ i))))
    refine ⟨Fin.cons x g,?_,?_⟩
    · intro i j e
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · exact (diff _ e.symm).elim
      · exact (diff _ e).elim
      exact congrArg Fin.succ (hg e)
    intro i
    obtain ⟨j,ej⟩ := h i
    exact ⟨j.succ,ej⟩

theorem rare_from_lists {v : ℕ → Prop} {b : Prop} (big : L < k)
    (h : ∀ f : Fin k → ℕ, Function.Injective f → (Errors (v ∘ f) b).card ≤ L) :
    Rare L (fun i => v i ≠ b) := by
  by_contra bad
  obtain ⟨f,hf,p⟩ := many_indices bad le_rfl
  obtain ⟨g,hg,t⟩ := extend_indices f hf big
  have sub : univ.image f ⊆ (Errors (v ∘ g) b).image g := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,eq⟩ := t i
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by simpa only [Function.comp_apply,eq] using p i⟩,eq⟩
  have cnt := (card_le_card sub).trans (card_image_le.trans (h g hg))
  rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin] at cnt
  exact Nat.not_succ_le_self _ cnt

end SparseFO
