module
public import SparseFO.Images
public import SparseFO.Streams

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X I J A : Type} {D : StructureOn L X} {M : Set X}

/-- Ordinary stability of each individual formula, including its
finite parameters. No uniformity in the size of a finite mark on an
interpreted sort is needed. -/
def StableTests (D : StructureOn L X) :=
  ∀ (I : Type) [Finite I] (J : Type) [Finite J] (R : (I → X) → (J → X) → Prop),
    BinaryOver D Set.univ R → ∃ n, ¬ Ladder R n

def FiniteTest (D : StructureOn L X) (M : Set X) (R : (A → X) → Prop) :=
  ∃ n, ∃ f : Fin n → A, ∃ S, Over D M S ∧ ∀ v, R v ↔ S (v ∘ f)

theorem finite_test [Finite I] {R : (I → X) → Prop} (h : Over D M R) (f : I → A) :
    FiniteTest D M (fun v => R (v ∘ f)) := by
  let _ := Fintype.ofFinite I
  let e := Fintype.equivFin I
  refine ⟨_,f ∘ e.symm,_,over_pre h e,fun v => ?_⟩
  simp [Function.comp_assoc]

theorem swap_draw (stable : StableTests D) {R : (A → X) → Prop}
    (h : FiniteTest D M R) (i : A) (P : Ultrafilter X) (Q : Ultrafilter (A → X)) :
    Mean P (fun x => Mean Q (fun v => R (Function.update v i x))) ↔
    Mean Q (fun v => Mean P (fun x => R (Function.update v i x))) := by
  obtain ⟨n,f,S,hs,e⟩ := h
  let g := fun j => if f j = i then Sum.inl () else Sum.inr j
  let H := fun (x : Unit → X) (y : Fin n → X) => S (Sum.elim x y ∘ g)
  have hh : BinaryOver D Set.univ H := by
    have eq (v : Unit ⊕ Fin n → X) : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v :=
      by funext k; cases k <;> rfl
    simp only [BinaryOver,H,eq]
    exact over_pre (over_top hs) g
  obtain ⟨d,ban⟩ := stable _ _ _ hh
  apply limits_commute (D := fun x v => R (Function.update v i x)) (n := d) _ P Q
  rintro ⟨a,b,r⟩
  apply ban
  refine ⟨fun j => Point (a j),fun j => b j ∘ f,fun j k => ?_⟩
  have same : Sum.elim (Point (a j)) (b k ∘ f) ∘ g = Function.update (b k) i (a j) ∘ f := by
    funext t
    by_cases ht : f t = i <;> simp [g,ht,Point]
  unfold H
  rw [same,← e]
  exact r j k

theorem fix_draw {R : (A → X) → Prop} (h : FiniteTest D M R) (i : A) {x : X}
    (hx : x ∈ M) : FiniteTest D M (fun v => R (Function.update v i x)) := by
  obtain ⟨n,f,S,hs,e⟩ := h
  let g := fun j => if f j = i then Sum.inl () else Sum.inr j
  refine ⟨n,f,_,over_fix hs g (a := Point x) (fun _ => hx),fun v => ?_⟩
  simp only [e]
  have same : Sum.elim (Point x) (v ∘ f) ∘ g = Function.update v i x ∘ f := by
    funext t
    by_cases ht : f t = i <;> simp [g,ht,Point]
  rw [same]

def Resamples (D : StructureOn L X) (M : Set X) (P : A → Ultrafilter X)
    (Q : Ultrafilter (A → X)) (i : A) :=
  ∀ R, FiniteTest D M R →
    (Mean Q R ↔ Mean Q (fun v => Mean (P i) (fun x => R (Function.update v i x))))

variable {P : A → Ultrafilter X} {Q : Ultrafilter (A → X)}

theorem resample_outer (stable : StableTests D) {i : A} (h : Resamples D M P Q i)
    {R : (A → X) → Prop} (hr : FiniteTest D M R) :
    Mean Q R ↔ Mean (P i) (fun x => Mean Q (fun v => R (Function.update v i x))) :=
  (h _ hr).trans (swap_draw stable hr i (P i) Q).symm

noncomputable def DrawAt (Q : Ultrafilter (A → X)) (i : A) (P : Ultrafilter X) :=
  P.bind fun x => Q.map (fun v => Function.update v i x)

theorem draw_at (Q : Ultrafilter (A → X)) (i : A) (P : Ultrafilter X)
    (R : (A → X) → Prop) :
    Mean (DrawAt Q i P) R ↔ Mean P (fun x => Mean Q (fun v => R (Function.update v i x))) := by
  change (∀ᶠ v in Filter.bind (P : Filter X)
    (fun x => Filter.map (fun v => Function.update v i x) Q), R v) ↔ _
  simp only [eventually_bind,eventually_map,Mean]

theorem draw_resamples (stable : StableTests D) (P : A → Ultrafilter X)
    (Q : Ultrafilter (A → X)) (i : A) : Resamples D M P (DrawAt Q i (P i)) i := by
  intro R hr
  rw [draw_at,draw_at]
  simp only [Function.update_idem,mean_const]
  exact swap_draw stable hr i (P i) Q

theorem draw_keeps {i j : A} (ne : i ≠ j) (h : Resamples D M P Q j)
    (hp : Mean (P i) (· ∈ M)) : Resamples D M P (DrawAt Q i (P i)) j := by
  intro R hr
  rw [draw_at,draw_at]
  apply eventually_congr
  apply Eventually.mono hp
  intro x hx
  simp only [Function.update_comm ne]
  exact h _ (fix_draw hr i hx)

theorem draw_finite (stable : StableTests D) (base : ∀ i, Mean (P i) (· ∈ M))
    (v : A → X) (fixed : Set A) (good : ∀ i ∈ fixed, Resamples D M P (pure v) i)
    (s : Finset A) : ∃ Q : Ultrafilter (A → X),
      Mean Q (fun w => ∀ i ∈ fixed, w i = v i) ∧ ∀ i, i ∈ fixed ∨ i ∈ s → Resamples D M P Q i := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨pure v,by simp [Mean],fun i h => good i (by simpa using h)⟩
  | @insert i s _ ih =>
    obtain ⟨R,a,h⟩ := ih
    by_cases hi : i ∈ fixed
    · refine ⟨R,a,fun j hj => h j ?_⟩
      rcases hj with b|b
      · exact Or.inl b
      rcases mem_insert.mp b with rfl|b
      · exact Or.inl hi
      exact Or.inr b
    refine ⟨DrawAt R i (P i),?_,?_⟩
    · rw [draw_at]
      exact Eventually.of_forall fun x => Eventually.mono a fun w hw j hj => by
        rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)),hw j hj]
    intro j hj
    by_cases e : i = j
    · subst j; exact draw_resamples stable P R i
    exact draw_keeps e (h j (hj.imp_right fun g => (mem_insert.mp g).resolve_left (Ne.symm e))) (base _)

theorem all_draws (stable : StableTests D) (base : ∀ i, Mean (P i) (· ∈ M))
    (v : A → X) (fixed : Set A) (good : ∀ i ∈ fixed, Resamples D M P (pure v) i) :
    ∃ Q : Ultrafilter (A → X), Mean Q (fun w => ∀ i ∈ fixed, w i = v i) ∧
      ∀ i, Resamples D M P Q i := by
  choose R fix h using draw_finite stable base v fixed good
  let U := Ultrafilter.of (atTop : Filter (Finset A))
  have bind (F : (A → X) → Prop) : Mean (U.bind R) F ↔ Mean U (fun s => Mean (R s) F) := by
    change (∀ᶠ x in Filter.bind (U : Filter (Finset A)) (fun s => R s), F x) ↔ _
    rw [eventually_bind]
    rfl
  refine ⟨U.bind R,(bind _).mpr (Eventually.of_forall fix),fun i F hF => ?_⟩
  rw [bind,bind]
  have hit : ∀ᶠ s in (U : Filter (Finset A)), {i} ⊆ s :=
    (eventually_ge_atTop ({i} : Finset A)).filter_mono (Ultrafilter.of_le _)
  exact eventually_congr (hit.mono fun s hs => h s i (Or.inr (hs (mem_singleton_self _))) _ hF)

end SparseFO
