module
public import SparseFO.Diagrams

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X I : Type} {D : StructureOn L X}

def Saturated (D : StructureOn L X) :=
  ∀ (M : Set X), M.Countable → ∀ S : Set ((Unit → X) → Prop), (∀ R ∈ S, Over D M R) →
    (∀ t : Finset ↥S, ∃ x, ∀ i ∈ t, i.val x) → ∃ x, ∀ R ∈ S, R x

theorem diagonal_selection {U : Ultrafilter ℕ} (high : (U : Filter ℕ) ≤ atTop)
    [Nonempty X] (p : ℕ → ℕ → X → Prop)
    (h : ∀ m, Mean U fun n => ∃ x, ∀ i ≤ m, p n i x) :
    ∃ f : ℕ → X, ∀ i, Mean U fun n => p n i (f n) := by
  let s := fun n => (range (n+1)).filter (fun m => ∃ x, ∀ i ≤ m, p n i x)
  have one (n) : ∃ x, ∀ i ∈ s n, p n i x := by
    by_cases ne : (s n).Nonempty
    · obtain ⟨x,g⟩ := (mem_filter.mp (max'_mem (s n) ne)).2
      exact ⟨x,fun _ a => g _ (le_max' _ _ a)⟩
    exact ⟨Classical.ofNonempty,fun i a => (ne ⟨i,a⟩).elim⟩
  choose f hf using one
  exact ⟨f,fun i => Eventually.mono (Eventually.and ((eventually_ge_atTop i).filter_mono high) (h i))
    (fun n g => hf n i (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le g.1),g.2⟩))⟩

theorem saturated_power [∀ n, Countable (L n)] [Nonempty X] {U : Ultrafilter ℕ}
    (high : (U : Filter ℕ) ≤ atTop) (D : StructureOn L X) :
    Saturated (PowerModel D U) := by
  intro M small S fo fin
  let _ : Nonempty (PowerSpace U X) := ⟨DiagonalAt U Classical.ofNonempty⟩
  let _ : Countable ↥S := (countable_over (I := Unit) (PowerModel D U) M small).mono fo
  obtain ⟨code,inj⟩ := Countable.exists_injective_nat ↥S
  have reps (i : ↥S) : ∃ R : ℕ → (Unit → X) → Prop,
      ∀ x, i.val (LiftBlock U x) ↔ Mean U (fun n => R n (x n)) := by
    obtain ⟨P,_,p,m,_,e⟩ := fo _ i.property
    obtain ⟨r,hr⟩ := power_marks U m
    exact ⟨fun n => RealSat D p (r n),fun x => (e _).symm.trans (power_truth U p m r hr x)⟩
  choose R eq using reps
  let test := fun n k x => ∀ i, code i = k → R i n x
  have ok (m) : Mean U fun n => ∃ x, ∀ i ≤ m, test n i x := by
    let s := ((range (m+1)).finite_toSet.preimage inj.injOn).toFinset
    obtain ⟨x,h⟩ := fin s
    have all : ∀ᶠ n in (U : Filter ℕ), ∀ i : ↥s, R i.val n (ReadBlock x n) := by
      refine eventually_all.mpr fun i => (eq _ _).mp ?_
      rw [block_read]
      exact h _ i.property
    refine all.mono fun n g => ⟨_,fun k hk i hi => g ⟨i,?_⟩⟩
    apply ((range (m+1)).finite_toSet.preimage inj.injOn).mem_toFinset.mpr
    exact mem_range.mpr (Nat.lt_succ_of_le (hi.symm ▸ hk))
  obtain ⟨f,hf⟩ := diagonal_selection high test ok
  exact ⟨LiftBlock U f,fun r hr => (eq ⟨r,hr⟩ _).mpr
    (Eventually.mono (hf (code ⟨r,hr⟩)) fun _ g => g ⟨r,hr⟩ rfl)⟩

theorem union_bound {A : ℕ → Set X} (inc : Monotone A) [Finite I]
    {f : I → X} (h : ∀ i, f i ∈ ⋃ n, A n) : ∃ n, ∀ i, f i ∈ A n := by
  let _ := Fintype.ofFinite I
  choose n hn using fun i => Set.mem_iUnion.mp (h i)
  exact ⟨univ.sup n,fun i => inc (le_sup (f := n) (mem_univ i)) (hn i)⟩

theorem elementary_union {A : ℕ → Set X} (inc : Monotone A)
    (el : ∀ n, ElementaryBase D (A n)) : ElementaryBase D (⋃ n, A n) := by
  rintro I _ R ⟨P,_,p,m,hm,e⟩ h
  let T := Σ i, ↥(m i)
  obtain ⟨n,g⟩ := union_bound inc (f := fun i : T => i.2.val) (fun i => hm _ i.2.property)
  obtain ⟨a,b,c⟩ := el n _ R ⟨P,inferInstance,p,m,fun i x hx => g ⟨i,x,hx⟩,e⟩ h
  exact ⟨a,fun i => Set.mem_iUnion.mpr ⟨n,b i⟩,c⟩

end SparseFO
