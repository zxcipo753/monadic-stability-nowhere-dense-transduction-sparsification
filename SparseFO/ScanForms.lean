module
public import SparseFO.ScanChoice

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section

variable {P I : Type} {q i j d : ℕ} {U V : Finset ℕ} {A B : Answer P} {F : GTest P}
structure ScanLocalLeaf (P : Type) (q : ℕ) (U : Finset ℕ) where
  vars : Finset ℕ
  sub : vars ⊆ U
  body : GTest P
  cert : (vars.Nonempty ∧ Budget (ScanInk P q) q vars body ∧ LocalAt q vars body) ∨
    (vars = ∅ ∧ ∃ M, ScanInk P q M ∧ body = SetBit M)

/-- One fixed finite test family and one Boolean truth table for all inputs.
Empty supports are reserved for truth constants obtained by set operations. -/
def ScanLocalForm (q : ℕ) (U : Finset ℕ) (A : Answer P) :=
  ∃ I : Type, Finite I ∧ ∃ (T : I → ScanLocalLeaf P q U) (b : (I → Prop) → Prop),
    ∀ G a, InGround G a U → (A G a ↔ b (fun i => Full (T i).body G a))

theorem scan_form_congr (h : ScanLocalForm q U A)
    (e : ∀ G a, InGround G a U → (A G a ↔ B G a)) : ScanLocalForm q U B := by
  obtain ⟨I,fi,T,b,ok⟩ := h
  exact ⟨I,fi,T,b,fun G a m => (e G a m).symm.trans (ok G a m)⟩

theorem scan_form_atom (sub : V ⊆ U) (non : V.Nonempty)
    (bud : Budget (ScanInk P q) q V F) (loc : LocalAt q V F) : ScanLocalForm q U (Full F) :=
  ⟨Unit,inferInstance,fun _ => ⟨V,sub,F,Or.inl ⟨non,bud,loc⟩⟩,fun v => v (),fun _ _ _ => Iff.rfl⟩

theorem scan_form_bit {M : Ink P} (h : ScanInk P q M) : ScanLocalForm q U (Full (SetBit M)) :=
  ⟨Unit,inferInstance,fun _ => ⟨∅,empty_subset _,_,Or.inr ⟨rfl,M,h,rfl⟩⟩,
    fun v => v (),fun _ _ _ => Iff.rfl⟩

theorem scan_form_const (p : Prop) : ScanLocalForm (P := P) q U (fun _ _ => p) :=
  ⟨Empty,inferInstance,Empty.elim,fun _ => p,fun _ _ _ => Iff.rfl⟩

theorem scan_form_neg (h : ScanLocalForm q U A) : ScanLocalForm q U (fun G a => ¬ A G a) := by
  obtain ⟨I,fi,T,b,ok⟩ := h
  exact ⟨I,fi,T,fun v => ¬ b v,fun G a m => not_congr (ok G a m)⟩

theorem scan_form_all [Finite I] {f : I → Answer P} (h : ∀ i, ScanLocalForm q U (f i)) :
    ScanLocalForm q U (fun G a => ∀ i, f i G a) := by
  unfold ScanLocalForm at h
  choose J fin existsT using h
  choose T b ok using existsT
  let _ := Fintype.ofFinite I
  let _ : ∀ i, Fintype (J i) := fun i => @Fintype.ofFinite _ (fin i)
  exact ⟨Σ i, J i,inferInstance,fun p => T p.1 p.2,
    fun v => ∀ i, b i (fun j => v ⟨i,j⟩),fun G a m => forall_congr' fun i => ok i G a m⟩

theorem scan_form_some [Finite I] {f : I → Answer P} (h : ∀ i, ScanLocalForm q U (f i)) :
    ScanLocalForm q U (fun G a => ∃ i, f i G a) := by
  simpa only [not_forall,not_not] using scan_form_neg (scan_form_all (f := fun i G a => ¬ f i G a)
    (fun i => scan_form_neg (h i)))

theorem scan_form_and (h : ScanLocalForm q U A) (g : ScanLocalForm q U B) :
    ScanLocalForm q U (fun G a => A G a ∧ B G a) := by
  obtain ⟨I,fi,T,b,ok⟩ := h
  obtain ⟨J,fj,T',b',ok'⟩ := g
  let _ := @Fintype.ofFinite I fi
  let _ := @Fintype.ofFinite J fj
  exact ⟨I ⊕ J,inferInstance,Sum.elim T T',fun v => b (v ∘ Sum.inl) ∧ b' (v ∘ Sum.inr),
    fun G a m => and_congr (ok G a m) (ok' G a m)⟩

theorem scan_form_or (h : ScanLocalForm q U A) (g : ScanLocalForm q U B) :
    ScanLocalForm q U (fun G a => A G a ∨ B G a) := by
  simpa only [← not_or,not_not] using scan_form_neg (scan_form_and (scan_form_neg h) (scan_form_neg g))

theorem scan_form_sign (h : ScanLocalForm q U A) (p : Prop) :
    ScanLocalForm q U (fun G a => A G a ↔ p) := by
  obtain ⟨I,fi,T,b,ok⟩ := h
  exact ⟨I,fi,T,fun v => b v ↔ p,fun G a m => iff_congr (ok G a m) Iff.rfl⟩

theorem scan_form_larger (h : ScanLocalForm q U A) (sub : U ⊆ V) : ScanLocalForm q V A := by
  obtain ⟨I,fi,T,b,ok⟩ := h
  exact ⟨I,fi,fun i => { T i with sub := (T i).sub.trans sub },b,
    fun G a m => ok G a fun j hj => m j (sub hj)⟩

theorem scan_form_ink {M : Ink P} (h : ScanInk P q M) (hi : i ∈ U) :
    ScanLocalForm q U (Full (OnInk M i)) :=
  scan_form_atom (singleton_subset_iff.mpr hi) (singleton_nonempty _) (.mark h) (local_ink _ _ _)

theorem scan_form_distance (P : Type) (hi : i ∈ U) (hj : j ∈ U) (le : d ≤ Span q) :
    ScanLocalForm q U (Full (CloseTo P i j d)) := by
  refine scan_form_atom (insert_subset hi (singleton_subset_iff.mpr hj)) (by simp) (.dist le)
    (local_pair (fun _ _ _ h => within_longer h le) ?_)
  exact fun _ _ _ _ sub balls => distance_fixed sub balls (by simp) (le.trans (span_radius _)) _
theorem scan_form_partition (test : ℕ → Answer P)
    (ready : ∀ i ∈ U, ScanLocalForm q U (test i))
    (branch : ∀ V ⊆ U, ∃ B, ScanLocalForm q U B ∧ ∀ G a, InGround G a U →
      (∀ i ∈ U, i ∈ V ↔ test i G a) → (B G a ↔ A G a)) : ScanLocalForm q U A := by
  let J := ↥U.powerset
  have sub (v : J) := mem_powerset.mp v.property
  choose b hb correct using fun v : J => branch v.val (sub v)
  let f : J → Answer P := fun v G a => (∀ i : U, test i G a ↔ i.val ∈ v.val) ∧ b v G a
  have ok (v) : ScanLocalForm q U (f v) :=
    scan_form_and (scan_form_all (f := fun i : U => fun G a => test i G a ↔ i.val ∈ v.val)
      fun i => scan_form_sign (ready _ i.property) _) (hb v)
  apply scan_form_congr (scan_form_some ok)
  intro G a m
  constructor
  · rintro ⟨v,e,h⟩
    exact (correct v G a m (fun i hi => (e ⟨i,hi⟩).symm)).mp h
  intro hit
  let v : J := ⟨U.filter (fun i => test i G a),mem_powerset.mpr (filter_subset _ _)⟩
  have e (i) (hi : i ∈ U) : i ∈ v.val ↔ test i G a :=
    ⟨fun b => (mem_filter.mp b).2,fun b => mem_filter.mpr ⟨hi,b⟩⟩
  exact ⟨v,fun i => (e i i.property).symm,(correct v G a m e).mpr hit⟩

theorem scan_budget_at_next (a : Budget (ScanInk P q) q U F) :
    Budget (ScanInk P (q+1)) (q+1) U F :=
  budget_raise a (fun _ => scan_next) (Nat.le_succ _)

end
end SparseFO
