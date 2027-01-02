module
public import SparseFO.LocalCertification

@[expose] public section
open Function
namespace SparseFO
variable {L : ℕ → Type} {I A U B X V : Type} [DecidableEq I] [Finite A]
    {P : SortBook L I A} {D : StructureOn L X}

def FirstCode (P : SortBook L I A) (D : StructureOn L X) (num : (A → X) → ℕ)
    (i : I) (a : A → X) :=
  LiveCode P D i a ∧ ∀ b, LiveCode P D i b →
    Interp D (QKernel P i) (Sum.elim a b) → num a ≤ num b

abbrev Kept (P : SortBook L I A) (D : StructureOn L X) (num : (A → X) → ℕ) :=
  Σ i, {a // FirstCode P D num i a}

def KeptNode {num : (A → X) → ℕ} (u : Kept P D num) :=
  QMk P D u.1 u.2.val u.2.property.1

theorem first_exists (ok : ValidKernels P D) (num : (A → X) → ℕ)
    (x : QNode P D) : ∃ u : Kept P D num, KeptNode u = x := by
  classical
  rcases x with ⟨i,r,a,h,e⟩
  let good (n : ℕ) := ∃ b, LiveCode P D i b ∧ CodeRow P D i b = r ∧ num b = n
  have ex : ∃ n, good n := ⟨_,a,h,e,rfl⟩
  obtain ⟨b,g,k,t⟩ := Nat.find_spec ex
  have first : FirstCode P D num i b := by
    refine ⟨g,?_⟩
    intro c hc rel
    rw [t]
    exact Nat.find_min' ex ⟨c,hc,((ok _ _ _ g hc).mp rel).symm.trans k,rfl⟩
  exact ⟨⟨i,b,first⟩,congrArg (Sigma.mk i) (Subtype.ext k)⟩

theorem first_codes (ok : ValidKernels P D) {num : (A → X) → ℕ} (inj : Injective num) :
    Bijective (KeptNode : Kept P D num → QNode P D) := by
  refine ⟨?_,first_exists ok num⟩
  rintro ⟨i,a,ha⟩ ⟨j,b,hb⟩ e
  have same : i = j := congrArg Sigma.fst e
  subst j
  have eq : CodeRow P D i a = CodeRow P D i b :=
    congrArg (fun z : QNode P D => z.2.val) e
  have ab := ha.2 b hb.1 ((ok _ _ _ ha.1 hb.1).mpr eq)
  have ba := hb.2 a ha.1 ((ok _ _ _ hb.1 ha.1).mpr eq.symm)
  exact congrArg (Sigma.mk i) (Subtype.ext (inj (le_antisymm ab ba)))

theorem read_kept [Finite V] {f : RawTable L I A V} (ok : InvariantTable P D f)
    {num : (A → X) → ℕ} (x : V → Kept P D num) :
    Interp D (f (fun i => (x i).1)) (fun j => (x j.1).2.val j.2) ↔
    (QLift P f).run D (KeptNode ∘ x) :=
  ok _ _ _ (fun i => ⟨(x i).2.property.1,rfl⟩)

theorem scan_first [Fintype X] [Fintype A] [DecidableEq A] (P : SortBook L I A) (D : StructureOn L X)
    (num : (A → X) → ℕ) (i : I) (a : A → X)
    (live : (A → X) → Bool) (eq : (A → X) → (A → X) → Bool)
    (dom : ∀ v, live v = true ↔ LiveCode P D i v)
    (ker : ∀ u v, eq u v = true ↔ Interp D (QKernel P i) (Sum.elim u v)) :
    (live a && (Finset.univ : Finset (A → X)).toList.all fun b => !(live b && eq a b && decide (num b < num a))) = true ↔
      FirstCode P D num i a := by
  classical
  simp only [Bool.and_eq_true,List.all_eq_true,Finset.mem_toList,Finset.mem_univ,true_implies,Bool.not_eq_true',
    Bool.eq_false_iff,dom,FirstCode]
  grind

end SparseFO
