module
public import SparseFO.CodeReading
public import SparseFO.Subdivide

@[expose] public section
open Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X P : Type} {L : ℕ → Type} {k p r t n h : ℕ} {A C : Finset X}

/-- A one-copy FO transduction. The image of the embedding is selected by
one more unary mark. The edge formula is interpreted on that domain. -/
def GraphOutput (K : Structures L) (φ : RealFO L P Bool) (G : Fin n → Fin n → Prop) :=
  ∃ (X : Type) (_ : Finite X) (D : StructureOn L X), K X D ∧
    ∃ (M : P → Finset X) (e : Fin n → X), Function.Injective e ∧
      ∀ i j, ReadEdge D φ M (e i) (e j) ↔ G i j

/-- Only the restriction to one copy of the non-universality hypothesis is needed. -/
def OneCopyDependent (K : Structures L) :=
  ∀ P : Type, [Finite P] → ∀ φ : RealFO L P Bool,
    ∃ n : ℕ, ∃ G : Fin n → Fin n → Prop, Simple G ∧ ¬ GraphOutput K φ G

theorem extend_target (G : Fin n → Fin n → Prop) (simple : Simple G) (nt : n ≤ t) :
    ∃ H : Fin t → Fin t → Prop, Simple H ∧
      ∀ i j, H (Fin.castLE nt i) (Fin.castLE nt j) ↔ G i j := by
  let e := Fin.castLE nt
  let H := fun x y => ∃ i j, G i j ∧ e i = x ∧ e j = y
  have inj : Function.Injective e := fun _ _ eq => Fin.ext (congrArg (@Fin.val t) eq)
  refine ⟨H,⟨?_,?_⟩,?_⟩
  · rintro x ⟨i,j,hit,eq,rfl⟩
    exact simple.1 _ ((inj eq) ▸ hit)
  · rintro _ _ ⟨i,j,hit,rfl,rfl⟩
    exact ⟨j,i,simple.2 _ _ hit,rfl,rfl⟩
  intro i j
  constructor
  · rintro ⟨a,b,hit,ha,hb⟩
    exact (show a = i from inj ha) ▸ (show b = j from inj hb) ▸ hit
  exact fun hit => ⟨i,j,hit,rfl,rfl⟩

theorem output_from_routes [Finite X] {K : Structures L} {D : StructureOn L X} (mem : K X D)
    (φ : CodeFormula L P k) (M : P → Finset X) {U : Fin k → Finset X} {f : X → Fin k → X}
    (one : SoleCode (IsCode D φ M) U C f)
    (R : Routes (Cooccurs C f) A t h) (le : h ≤ p)
    (G : Fin n → Fin n → Prop) (simple : Simple G) (nt : n ≤ t) :
    GraphOutput K (SymTravel (CodeEdge φ) p) G := by
  obtain ⟨H,hs,ext⟩ := extend_target G simple nt
  let F := StepOf R H
  let marks := FlagMarks M U C f F
  let e := Fin.castLE nt
  have inj : Function.Injective e := fun _ _ eq => Fin.ext (congrArg (@Fin.val t) eq)
  refine ⟨X,inferInstance,D,mem,StopMarks (BranchMarks R) marks,R.root ∘ e,
    R.inj.comp inj,fun i j => ?_⟩
  have eq : ReadEdge D (CodeEdge φ) marks = StepOf R H :=
    code_edge D φ M one F (step_in_graph R H)
  rw [sym_travel,eq,Function.comp_apply,Function.comp_apply,travel_edges R H le,
    travel_edges R H le,← ext]
  constructor
  · exact fun cases => cases.elim And.right (fun h => hs.2 _ _ h.2)
  intro hit
  change H (e i) (e j) at hit
  rcases lt_trichotomy (e i) (e j) with lt|same|gt
  · exact Or.inl ⟨lt,hit⟩
  · exact (hs.1 _ (same ▸ hit)).elim
  exact Or.inr ⟨gt,hs.2 _ _ hit⟩

theorem support_density [Finite P] {K : Structures L} (dep : OneCopyDependent K)
    (φ : CodeFormula L P k) (p : ℕ) :
    ∃ c : ℕ, ∀ (X : Type) [Finite X] (D : StructureOn L X), K X D →
      ∀ (M : P → Finset X) (U : Fin k → Finset X) (C : Finset X) (f : X → Fin k → X),
      SoleCode (IsCode D φ M) U C f → ∀ (r : ℕ), 0 < r →
      ∀ s : Finset X, s.card < r^p → IncCount (Cooccurs C f) s s ≤ c*r*s.card := by
  let _ := Fintype.ofFinite P
  obtain ⟨n,G,simple,no⟩ := dep _ (SymTravel (CodeEdge φ) (2^p))
  refine ⟨DensityCost (n+1) p,?_⟩
  intro X finite D mem M U C f one r hr s small
  by_contra! big
  obtain ⟨_,_,le,⟨R⟩⟩ := dyadic_subdivision (Nat.succ_pos n) hr (cooccurs_simple C f) small big
  exact no (output_from_routes mem φ M one R le G simple (Nat.le_succ n))

theorem tuple_box (B A : Finset X) (f : X → Fin k → X)
    (inj : Set.InjOn f B) (inA : ∀ y ∈ B, ∀ i, f y i ∈ A) :
    B.card ≤ A.card ^ k := by
  let g := fun (y : B) (i : Fin k) => (⟨f y i,inA y y.property i⟩ : A)
  have ginj : Function.Injective g := by
    intro y z eq
    exact Subtype.ext (inj y.property z.property (funext fun i =>
      congrArg Subtype.val (congrFun eq i)))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective g ginj

theorem sparse_tuple_count {E : X → X → Prop} {d : ℕ} (pos : 0 < k)
    (low : ∀ s ⊆ A, IncCount E s s ≤ d*s.card)
    (f : X → Fin k → X) (inj : Set.InjOn f C) (inA : ∀ y ∈ C, ∀ i, f y i ∈ A)
    (clique : ∀ y ∈ C, ∀ i j, f y i ≠ f y j → E (f y i) (f y j)) :
    C.card ≤ A.card*(d+1)^k := by
  induction A using Finset.strongInductionOn generalizing C with
  | _ A ih =>
    by_cases non : A.Nonempty
    · have degree : IncCount E A A ≤ ∑ _ ∈ A, d := by
        simpa [Nat.mul_comm] using low A Subset.rfl
      obtain ⟨x,hx,dx⟩ := exists_le_of_sum_le non degree
      let P := fun y => ∃ i, f y i = x
      let b := C.filter P
      let c := C.filter fun y => ¬ P y
      have bc : b ⊆ C := filter_subset _ _
      have cc : c ⊆ C := filter_subset _ _
      have near : b.card ≤ (d+1)^k := by
        have sub (y) (hy : y ∈ b) (j) : f y j ∈ insert x (A.filter (E x)) := by
          obtain ⟨m,i,eq⟩ := mem_filter.mp hy
          by_cases same : f y j = x
          · exact mem_insert.mpr (Or.inl same)
          exact mem_insert_of_mem (mem_filter.mpr ⟨inA y m j,
            eq ▸ clique y m i j (fun e => same (e.symm.trans eq))⟩)
        apply (tuple_box b _ f (inj.mono (show (↑b : Set X) ⊆ C from bc)) sub).trans
        exact Nat.pow_le_pow_left ((card_insert_le _ _).trans (Nat.succ_le_succ dx)) _
      have far : c.card ≤ (A.erase x).card*(d+1)^k := by
        refine ih _ (erase_ssubset hx) (fun s hs => low _ (hs.trans (erase_subset _ _)))
          (inj.mono (show (↑c : Set X) ⊆ C from cc)) ?_ (fun y m => clique y (cc m))
        intro y hy i
        exact mem_erase.mpr ⟨fun e => (mem_filter.mp hy).2 ⟨i,e⟩,inA y (cc hy) i⟩
      have eq : b.card + c.card = C.card := card_filter_add_card_filter_not P
      rw [← eq,← card_erase_add_one hx,Nat.succ_mul,Nat.add_comm b.card]
      exact Nat.add_le_add far near
    have empty : C = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      non ⟨_,inA y hy ⟨0,pos⟩⟩
    simp [empty]

end
end SparseFO
