module
public import SparseFO.TraceFormula

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {X : Type} {K : Structures L} {d : ℕ} {ε : ℝ}

def TraceAt (R : X → X → Prop) (A : Finset X) (x : X) := A.filter (R x)

theorem trace_reps (R : X → X → Prop) (A C : Finset X) :
    ∃ B : Finset X, (C.image (TraceAt R A)).card ≤ B.card ∧ Set.InjOn (TraceAt R A) B := by
  let T := C.image (TraceAt R A)
  have rep (t : ↥T) : ∃ x, TraceAt R A x = t.val := by
    obtain ⟨x,_,e⟩ := mem_image.mp t.property
    exact ⟨x,e⟩
  choose f hf using rep
  let B := univ.image f
  refine ⟨B,?_,?_⟩
  · apply le_trans _ (card_image_le (s := B) (f := TraceAt R A))
    apply card_le_card
    exact fun t ht => mem_image.mpr ⟨f ⟨t,ht⟩,mem_image_of_mem _ (mem_univ _),hf _⟩
  intro x hx y hy eq
  obtain ⟨s,_,rfl⟩ := mem_image.mp hx
  obtain ⟨t,_,rfl⟩ := mem_image.mp hy
  rw [hf,hf] at eq
  exact congrArg f (Subtype.ext eq)

def CodeGroup (D : StructureOn L X) (r : Bare L TwoRoles) (A B : Finset X) (p : SignedSample d) :=
  B.filter fun y => ∃ v, IsCode D (TraceFormula r p) (fun _ => A) y v

theorem trace_disjoint (D : StructureOn L X) (r : Bare L TwoRoles) (A B : Finset X)
    (inj : Set.InjOn (TraceAt (AtPair D r) A) B) (p : SignedSample d) :
    DisjointCodes A (CodeGroup D r A B p) (IsCode D (TraceFormula r p) (fun _ => A)) := by
  refine ⟨fun _ m => (mem_filter.mp m).2,fun _ _ _ h => ((trace_formula _ _ _ _ _ _).mp h).1,?_⟩
  intro y hy z hz v u w
  apply inj (mem_filter.mp hy).1 (mem_filter.mp hz).1
  ext x
  rw [TraceAt,TraceAt,mem_filter,mem_filter]
  exact and_congr_right fun hx => (((trace_formula _ _ _ _ _ _).mp u).2 x hx).symm.trans
    (((trace_formula _ _ _ _ _ _).mp w).2 x hx)

theorem cover_traces (D : StructureOn L X) (r : Bare L TwoRoles)
    (low : ¬ Tree (AtPair D r) d (fun _ => True)) (A B : Finset X) (ne : A.Nonempty) :
    B.card ≤ ∑ p : SignedSample d, (CodeGroup D r A B p).card := by
  apply le_trans _ (card_biUnion_le (s := univ) (t := CodeGroup D r A B))
  apply card_le_card
  intro y hy
  obtain ⟨p,v,h,g⟩ := signed_sample (y := y) ne low trivial
  exact mem_biUnion.mpr ⟨p,mem_univ _,mem_filter.mpr
    ⟨hy,v,(trace_formula D r p A y v).mpr ⟨h,g⟩⟩⟩

theorem singleton_tree (low : SingletonBounds K) (r : Bare L TwoRoles) :
    ∃ d, 0 < d ∧ ∀ X D, K X D → ¬ Tree (AtPair D r) d (fun _ => True) := by
  let p : BlockFO L Empty 1 1 :=
    .subst id (Sum.map (fun _ => 0) (fun _ => 0)) r
  obtain ⟨n,ban⟩ := low Empty p
  obtain ⟨d,t⟩ := rank_from_ladders n
  refine ⟨d+1,Nat.succ_pos _,?_⟩
  intro X D mem g
  obtain ⟨_,e,_⟩ := g
  apply t _ _ _ _ (tree_mono e (fun _ _ => trivial))
  rintro ⟨a,b,k⟩
  apply ban _ _ mem (fun _ => ∅)
  refine ⟨fun i _ => a i,fun j _ => b j,?_⟩
  intro i j
  have eq : Sum.elim (fun _ : Fin 1 => a i) (fun _ : Fin 1 => b j) ∘
      Sum.map (fun _ : Unit => 0) (fun _ : Unit => 0) = AtTwo (a i) (b j) := by
    funext z; cases z <;> rfl
  unfold Evaluate p
  rw [RealSat,eq]
  exact k i j

theorem stable_traces (low : SingletonBounds K) (r : Bare L TwoRoles) (eps : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (X : Type) [Finite X] (D : StructureOn L X), K X D →
      ∀ A C : Finset X, A.Nonempty →
        ((C.image (TraceAt (AtPair D r) A)).card : ℝ) ≤ c * (1 + A.card : ℝ)^(1+ε) := by
  obtain ⟨d,pos,tree⟩ := singleton_tree low r
  choose c nn b using fun p : SignedSample d => stable_code_growth low (TraceFormula r p) pos eps
  refine ⟨∑ p, c p,sum_nonneg (fun p _ => nn p),?_⟩
  intro X inst D mem A C ne
  obtain ⟨B,sz,inj⟩ := trace_reps (AtPair D r) A C
  have e := sz.trans (cover_traces D r (tree _ _ mem) A B ne)
  rw [sum_mul]
  apply le_trans (Nat.cast_le.mpr e)
  rw [Nat.cast_sum]
  exact sum_le_sum fun p _ => b p X D mem (fun _ => A) A _ (trace_disjoint D r A B inj p)

end
end SparseFO
