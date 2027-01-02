module
public import SparseFO.Limits
public import Mathlib.Order.Filter.Cofinite

@[expose] public section
open Filter
namespace SparseFO

variable {W Z : Type*}

/-- A complete decision tree with a row in the indicated set at every leaf. -/
def Tree (D : W → Z → Prop) : ℕ → (W → Prop) → Prop
  | 0, S => ∃ w, S w
  | d+1, S => ∃ z, Tree D d (fun w => S w ∧ D w z) ∧ Tree D d (fun w => S w ∧ ¬ D w z)

def FiniteRank (D : W → Z → Prop) : Prop := ∃ d, ¬ Tree D d (fun _ => True)

def Compatible (D : W → Z → Prop) (f : Z → Prop) (s : Finset Z) (w : W) : Prop :=
  ∀ z ∈ s, D w z ↔ f z

/-- Profiles with a tree of depth d in every finite neighborhood. -/
def Stratum (D : W → Z → Prop) (d : ℕ) : Set (Z → Prop) :=
  {f | ∀ s : Finset Z, Tree D d (Compatible D f s)}

def Preserves (D : W → Z → Prop) (u : Equiv.Perm W) (v : Equiv.Perm Z) : Prop :=
  ∀ w z, D (u w) (v z) ↔ D w z

variable {D : W → Z → Prop} {d : ℕ}

theorem tree_transport (u : Equiv.Perm W) (v : Equiv.Perm Z) (e : Preserves D u v)
    {S T : W → Prop} (h : Tree D d S) (inc : ∀ w, S w → T (u w)) : Tree D d T := by
  induction d generalizing S T with
  | zero =>
    obtain ⟨w,hw⟩ := h
    exact ⟨u w,inc w hw⟩
  | succ d ih =>
    obtain ⟨z,l,r⟩ := h
    exact ⟨v z,ih l (fun w a => ⟨inc w a.1,(e w z).mpr a.2⟩),
      ih r (fun w a => ⟨inc w a.1,fun b => a.2 ((e w z).mp b)⟩)⟩

theorem tree_mono {S T : W → Prop} (h : Tree D d S) (i : ∀ w, S w → T w) : Tree D d T :=
  tree_transport (Equiv.refl _) (Equiv.refl _) (fun _ _ => Iff.rfl) h i

theorem tree_witness {S : W → Prop} (h : Tree D d S) : ∃ w, S w := by
  induction d generalizing S with
  | zero => exact h
  | succ d ih =>
    obtain ⟨_,l,_⟩ := h
    obtain ⟨w,hw,_⟩ := ih l
    exact ⟨w,hw⟩

theorem stratum_invariant {f : Z → Prop} (hf : f ∈ Stratum D d)
    (u : Equiv.Perm W) (v : Equiv.Perm Z) (e : Preserves D u v) :
    f ∘ v.symm ∈ Stratum D d := by
  classical
  intro s
  apply tree_transport u v e (hf (s.image v.symm))
  intro w hw z hz
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    (e w (v.symm z)).trans (hw _ (Finset.mem_image_of_mem _ hz))

theorem split_stratum (inf : (Stratum D d).Infinite) : (Stratum D (d+1)).Nonempty := by
  classical
  let A := ↥(Stratum D d)
  let : Infinite A := inf.to_subtype
  let U := Ultrafilter.of (cofinite : Filter A)
  let p := fun z => ∀ᶠ f in (U : Filter A), f.val z
  refine ⟨p, ?_⟩
  intro s
  have many : ∀ᶠ f in (U : Filter A), ∀ z ∈ s, f.val z ↔ p z := by
    apply (eventually_all_finset s).mpr
    intro z _
    by_cases h : p z
    · exact Eventually.mono h fun _ a => iff_of_true a h
    · exact (Ultrafilter.eventually_not.mpr h).mono fun _ a => iff_of_false a h
  obtain ⟨f,hf⟩ := many.exists
  obtain ⟨g,hg,ne⟩ := (many.and ((eventually_cofinite_ne f).filter_mono
    (Ultrafilter.of_le cofinite))).exists
  have diff : ∃ z, ¬ (f.val z ↔ g.val z) := by
    by_contra! h
    exact ne (Subtype.ext (funext fun z => propext (h z).symm))
  obtain ⟨z,hz⟩ := diff
  have liftTree (a : A) (ha : ∀ i ∈ s, a.val i ↔ p i) :
      Tree D d (fun w => Compatible D p s w ∧ (D w z ↔ a.val z)) :=
    tree_mono (a.property (insert z s)) fun _ hw =>
      ⟨fun i hi => (hw i (Finset.mem_insert_of_mem hi)).trans (ha i hi),
        hw z (Finset.mem_insert_self _ _)⟩
  refine ⟨z,?_⟩
  by_cases h : f.val z
  · have hn : ¬ g.val z := fun t => hz (iff_of_true h t)
    exact ⟨tree_mono (liftTree f hf) fun _ a => ⟨a.1,a.2.mpr h⟩,
      tree_mono (liftTree g hg) fun _ a => ⟨a.1,fun t => hn (a.2.mp t)⟩⟩
  · have hy : g.val z := Classical.byContradiction fun t => hz (iff_of_false h t)
    exact ⟨tree_mono (liftTree g hg) fun _ a => ⟨a.1,a.2.mpr hy⟩,
      tree_mono (liftTree f hf) fun _ a => ⟨a.1,fun t => h (a.2.mp t)⟩⟩

/-- S3.6. Invariance under all automorphisms at once. No countability needed. -/
theorem finite_invariant [Nonempty W] (hr : FiniteRank D) :
    ∃ F : Set (Z → Prop), F.Nonempty ∧ F.Finite ∧
      (∀ f ∈ F, ∀ s : Finset Z, ∃ w, Compatible D f s w) ∧
      ∀ f ∈ F, ∀ u v, Preserves D u v → f ∘ v.symm ∈ F := by
  have last : ∃ k, (Stratum D k).Nonempty ∧ (Stratum D k).Finite := by
    by_contra bad
    have all : ∀ k, (Stratum D k).Nonempty := by
      intro k
      induction k with
      | zero =>
        obtain ⟨w⟩ := ‹Nonempty W›
        exact ⟨D w,fun _ => ⟨w,fun _ _ => Iff.rfl⟩⟩
      | succ k ih => exact split_stratum fun fin => bad ⟨k,ih,fin⟩
    obtain ⟨k,hk⟩ := hr
    obtain ⟨_,hp⟩ := all k
    exact hk (tree_mono (hp ∅) fun _ _ => trivial)
  obtain ⟨k,hn,hf⟩ := last
  exact ⟨Stratum D k,hn,hf,fun _ h s => tree_witness (h s),
    fun _ h u v e => stratum_invariant h u v e⟩

/-- S3.7, stated for sequences of automorphisms, including repetitions. -/
theorem no_opposite [Nonempty W] (hr : FiniteRank D) (z : Z)
    (a b : ℕ → Equiv.Perm Z) (ha : ∀ i, ∃ u, Preserves D u (a i))
    (hb : ∀ i, ∃ u, Preserves D u (b i))
    (zeros : ∀ w i j, D w (a i z) → D w (a j z) → i = j)
    (ones : ∀ w i j, ¬ D w (b i z) → ¬ D w (b j z) → i = j) : False := by
  classical
  obtain ⟨F,⟨f,hf⟩,fin,cl,inv⟩ := finite_invariant hr
  have twice (v : ℕ → Equiv.Perm Z) (h : ∀ i, ∃ u, Preserves D u (v i)) :
      ∃ i j w, i ≠ j ∧ (D w (v i z) ↔ f z) ∧ (D w (v j z) ↔ f z) := by
    have maps : Set.MapsTo (fun i => f ∘ (v i).symm) Set.univ F := by
      intro i _
      obtain ⟨u,e⟩ := h i
      exact inv f hf u _ e
    obtain ⟨i,_,j,_,ne,eq⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo maps fin
    obtain ⟨w,hw⟩ := cl _ (maps (Set.mem_univ i)) {v i z,v j z}
    refine ⟨i,j,w,ne,?_,?_⟩
    · simpa using hw (v i z) (by simp)
    · have r := hw (v j z) (by simp)
      change D w (v j z) ↔ (f ∘ (v i).symm) (v j z) at r
      rw [eq] at r
      simpa using r
  by_cases h : f z
  · obtain ⟨i,j,w,ne,hi,hj⟩ := twice a ha
    exact ne (zeros w i j (hi.mpr h) (hj.mpr h))
  · obtain ⟨i,j,w,ne,hi,hj⟩ := twice b hb
    exact ne (ones w i j (h ∘ hi.mp) (h ∘ hj.mp))

end SparseFO
