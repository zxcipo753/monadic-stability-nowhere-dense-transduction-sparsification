module
public import SparseFO.LowerPairs

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

abbrev InputPanel (D : PoolData L X) := Panel (PoolTheory D) (PoolTags D)

theorem code_finite {p} (c : TagCode D p) (o : Ω) [Finite (X o)] :
    Finite {x // InsideTag (D o) p x} := by
  choose a e using fun x : {x // InsideTag (D o) p x} => c.onto o _ x.property
  apply Finite.of_injective a
  intro x y h
  have g := e x
  rw [h] at g
  exact Subtype.ext (c.single _ _ _ _ g (e y))

/-- Uniform translations for all full tests on any finite list of codes.
These include domains, equality, the unary lamps and the stored links. -/
def TranslatesTags (A : ∀ o, StructureOn L (X o)) (D : PoolData L X) :=
  ∀ (I : Type) [Finite I] (l : I → Bare (PoolLang L) Unit)
    (c : ∀ i, TagCode D (l i)) (p : Bare (PoolLang L) I),
    FamilyTest A (fun o v => ∃ a, ReadsTags c o v a ∧ Interp (D o) p a)

def SparseAnswer (A : ∀ o, StructureOn L (X o)) (u : Fin n → Presented X)
    (r : Bare L (Places u)) :=
  ∃ (F : PoolData L X) (s : InputPanel F) (d : ℕ) (idx : Fin n → IndexTag s)
    (c : ∀ i, TagCode F (LabelAt s.1 (idx i)).val) (q : Bare L (TagSlots c)) (p : PublicText s n),
    SpecOf c = u ∧ HEq q r ∧ TranslatesTags A F ∧
    (∀ i : IndexTag s, ∃ b : TagCode F (LabelAt s.1 i).val, AdmissibleSort A (Describes b)) ∧
    ∀ o, (Finite (X o) → Finite (NamedPoint s (F o))) ∧
      (∀ b, ¬ RectangleOf ((TaggedFacts s (F o)).binary b) d) ∧
      (∀ a, WellSorted (SpecOf c) o a → ∃ z : Fin n → NamedPoint s (F o),
        ReadsTags c o a (ForgetName ∘ z) ∧ ∀ i, (z i).val.1 = idx i) ∧
      ∀ a (z : Fin n → NamedPoint s (F o)), ReadsTags c o a (ForgetName ∘ z) →
        (Sat (TaggedFacts s (F o)) p z ↔ Interp (A o) q a)

def InvariantFO (A : ∀ o, StructureOn L (X o)) (u : I → Presented X) (r : Bare L (Places u)) :=
  ∀ o a b, WellSorted u o a → WellSorted u o b → SamePicks u o a b →
    (Interp (A o) r a ↔ Interp (A o) r b)

variable [∀ k, Countable (L k)] [∀ o, Nonempty (X o)] (A : ∀ o, StructureOn L (X o))
    (low : SingletonBounds (RealFamily A))
include low

theorem panel_finite (j : ℕ → PoolJob) (s : InputPanel (WholePool A j)) (o : Ω)
    [Finite (X o)] : Finite (NamedPoint s (WholePool A j o)) := by
  apply named_finite
  intro p e
  obtain ⟨c,_⟩ := lower_sort A j (whole_pull A j low) e.1
  exact code_finite c o

theorem answer_codes (j : ℕ → PoolJob) (fair : FairPool j) (pos : 0 < n)
    (l : Fin n → Bare (PoolLang L) Unit) (leg : ∀ i, PoolTags (WholePool A j) (l i))
    (b : ∀ i, TagCode (WholePool A j) (l i)) (r : Bare L (TagSlots b))
    (inv : InvariantFO A (SpecOf b) r) : SparseAnswer A (SpecOf b) r := by
  let F := WholePool A j
  obtain ⟨g,h⟩ := read_up A j b r
  obtain ⟨s,d,ix,p,t,e⟩ := uniform_panel (theory_low (whole_stable A j low)) (theory_closed F)
    (pool_formation A j fair) (fun _ : Unit => n) (fun _ => pos) (fun _ => l) (fun _ => g)
    (fun _ => leg)
  have labels : (fun i => (LabelAt s.1 (ix () i)).val) = l := funext (t ())
  let pull : RealPull A F := whole_pull A j low
  have ans (l' : Fin n → Bare (PoolLang L) Unit) (eq : l' = l) :
      ∃ (c : ∀ i, TagCode F (l' i)) (q : Bare L (TagSlots c)), SpecOf c = SpecOf b ∧ HEq q r ∧
      (∀ o a, WellSorted (SpecOf c) o a → ∃ z : Fin n → NamedPoint s (F o),
        ReadsTags c o a (ForgetName ∘ z) ∧ ∀ i, (z i).val.1 = ix () i) ∧
      ∀ o a (z : Fin n → NamedPoint s (F o)), ReadsTags c o a (ForgetName ∘ z) →
        (Sat (TaggedFacts s (F o)) (p ()) z ↔ Interp (A o) q a) := by
    subst l'
    refine ⟨b,r,rfl,HEq.rfl,?_,?_⟩
    · intro o a ha
      obtain ⟨v,m⟩ := (picks_exist b o a).mp ha
      obtain ⟨z,mz,hz⟩ := (e _ _ (theory_contains F o)).2.1 () v
        (fun i => (b i).typed _ _ _ (m i))
      exact ⟨z,by rw [mz]; exact m,hz⟩
    intro o a z t
    rw [(e _ _ (theory_contains F o)).2.2 () z (fun i => (b i).typed _ _ _ (t i)),h]
    refine ⟨?_,fun ha => ⟨a,t,ha⟩⟩
    rintro ⟨y,w,k⟩
    exact (inv o y a ((picks_exist _ _ _).mpr ⟨_,w⟩) ((picks_exist _ _ _).mpr ⟨_,t⟩)
      ((picks_eq b w t).mpr rfl)).mp k
  obtain ⟨c,q,eq,he,y,z⟩ := ans _ labels
  refine ⟨F,s,d,ix (),c,q,p (),eq,he,fun _ _ _ c => read_down c pull,
    fun i => lower_sort A j pull (LabelAt s.1 i).property.1,fun o => ⟨?_,
      (e _ _ (theory_contains F o)).1,y o,z o⟩⟩
  intro f
  exact panel_finite A low j s o

/-- Theorem 8.1. No assumptions on an ambient extension, no externally
supplied sort operations and no restriction to finite models. -/
theorem encoding_relation (pos : 0 < n) (u : Fin n → Presented X) (r : Bare L (Places u))
    (leg : ∀ i, AdmissibleSort A (u i)) (inv : InvariantFO A u r) :
    SparseAnswer A u r := by
  obtain ⟨j,h⟩ := repeat_jobs
  have w := fun i => carry_sort A j h (leg i)
  unfold Carried at w
  choose l e c t using w
  have eq : SpecOf c = u := funext t
  subst u
  exact answer_codes A low j h pos l e c r inv

end
end SparseFO
