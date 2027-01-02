module
public import SparseFO.ColumnScript

@[expose] public section
open Function Finset
namespace SparseFO
variable {P I : Type} {q i j d : ℕ} {U V : Finset ℕ} {A B : Answer P} {F : GTest P}

def scriptConvert (h : LocalScript q U A)
    (e : ∀ G a, InGround G a U → (A G a ↔ B G a)) : LocalScript q U B :=
  @LocalScript.mk _ _ _ _ h.index h.finite h.comparison h.leaves h.table
    fun G a m v b => (h.law G a m v b).trans (e G a m)

def scriptAtom (sub : V ⊆ U) (n : V.Nonempty)
    (b : TestScript (ColumnScript P q) q V F) (h : LocalAt q V F) :
    LocalScript q U (Full F) :=
  ⟨Unit,fun _ => ⟨V,sub,F,.test n b h⟩,fun v => v (),fun _ _ _ _ t => t ()⟩

def scriptBit {M : Ink P} (h : ColumnScript P q M) :
    LocalScript q U (Full (SetBit M)) :=
  ⟨Unit,fun _ => ⟨∅,empty_subset _,_,.bit h⟩,fun v => v (),fun _ _ _ _ t => t ()⟩

def scriptConst (p : Prop) [Decidable p] :
    LocalScript q U (fun (_ : Canvas P) _ => p) :=
  ⟨Empty,Empty.elim,fun _ => decide p,fun _ _ _ _ _ => decide_eq_true_iff⟩

def scriptNot (h : LocalScript q U A) : LocalScript q U (fun G a => ¬ A G a) :=
  @LocalScript.mk _ _ _ _ h.index h.finite h.comparison h.leaves (fun v => !h.table v)
    fun G a m v b => by rw [Bool.not_eq_true',← Bool.not_eq_true,h.law G a m v b]

def scriptSign (h : LocalScript q U A) (p : Prop) [Decidable p] :
    LocalScript q U (fun G a => A G a ↔ p) := by
  by_cases e : p
  · simp only [e,iff_true]; exact h
  simp only [e,iff_false]; exact scriptNot h

def scriptWider (h : LocalScript q U A) (e : U ⊆ V) : LocalScript q V A :=
  @LocalScript.mk _ _ _ _ h.index h.finite h.comparison
    (fun i => {h.leaves i with sub := (h.leaves i).sub.trans e}) h.table
    (fun G a m => h.law G a (fun j t => m j (e t)))

def scriptAll [Fintype I] [DecidableEq I] {f : I → Answer P}
    (h : ∀ i, LocalScript q U (f i)) : LocalScript q U (fun G a => ∀ i, f i G a) := by
  letI : ∀ i, Fintype (h i).index := fun i => (h i).finite
  letI : ∀ i, DecidableEq (h i).index := fun i => (h i).comparison
  refine ⟨Σ i, (h i).index,fun j => (h j.1).leaves j.2,
    fun v => decide (∀ i, (h i).table (fun j => v ⟨i,j⟩) = true),?_⟩
  intro G a m v b
  rw [decide_eq_true_eq]
  exact forall_congr' fun i => (h i).law G a m _ (fun j => b ⟨i,j⟩)

def scriptSome [Fintype I] [DecidableEq I] {f : I → Answer P}
    (h : ∀ i, LocalScript q U (f i)) : LocalScript q U (fun G a => ∃ i, f i G a) :=
  scriptConvert (scriptNot (scriptAll (f := fun i G a => ¬ f i G a)
    (fun i => scriptNot (h i)))) (by intros; simp)

def scriptAnd (h : LocalScript q U A) (g : LocalScript q U B) :
    LocalScript q U (fun G a => A G a ∧ B G a) := by
  letI := h.finite
  letI := h.comparison
  letI := g.finite
  letI := g.comparison
  refine ⟨h.index ⊕ g.index,Sum.elim h.leaves g.leaves,
    fun v => h.table (v ∘ Sum.inl) && g.table (v ∘ Sum.inr),?_⟩
  intro G a m v b
  rw [Bool.and_eq_true]
  exact and_congr (h.law G a m _ (fun i => b (.inl i))) (g.law G a m _ (fun i => b (.inr i)))

def scriptOr (h : LocalScript q U A) (g : LocalScript q U B) :
    LocalScript q U (fun G a => A G a ∨ B G a) :=
  scriptConvert (scriptNot (scriptAnd (scriptNot h) (scriptNot g))) (by intros; tauto)

def scriptMark {M : Ink P} (h : ColumnScript P q M) (hi : i ∈ U) :
    LocalScript q U (Full (OnInk M i)) :=
  scriptAtom (singleton_subset_iff.mpr hi) (singleton_nonempty _) (.mark h) (local_ink _ _ _)

def scriptDistance (P : Type) (hi : i ∈ U) (hj : j ∈ U) (le : d ≤ Span q) :
    LocalScript q U (Full (CloseTo P i j d)) :=
  scriptAtom (insert_subset hi (singleton_subset_iff.mpr hj)) (by simp) (.dist le)
    (local_pair (fun _ _ _ h => within_longer h le)
      (fun _ _ _ _ sub balls => distance_fixed sub balls (by simp) (le.trans (span_radius _)) _))

end SparseFO
