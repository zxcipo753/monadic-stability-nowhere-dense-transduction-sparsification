module
public import SparseFO.MinorTests
public import SparseFO.RowBarrier

@[expose] public section
open Filter Function Finset
open scoped Classical
namespace SparseFO

/-- All predicates are formulas in the original language. Taking the unary
and binary symbols themselves gives the ordinary relational vocabulary. -/
structure RowLanguage (L : ℕ → Type) (U V : Type) where
  distinguished : Bare L Unit
  edge : Bare L TwoRoles
  unary : U → Bare L Unit
  binary : V → Bare L TwoRoles

variable {L : ℕ → Type} {U V X I : Type} {n : ℕ} {W : I → Type}
    (s : RowLanguage L U V)

def SectionSet (D : StructureOn L X) : Set X :=
  {x | Interp D s.distinguished (Point x)}

def RowFacts (D : StructureOn L X) : Facts U V Empty X :=
  ⟨fun b x => Interp D (s.unary b) (Point x),fun b => AtPair D (s.binary b),Empty.elim⟩

def SupportedFacts (D : StructureOn L X) :=
  Simple (AtPair D s.edge) ∧ ∀ b x y, (RowFacts s D).binary b x y →
    x = y ∨ AtPair D s.edge x y ∨ x ∈ SectionSet s D ∧ y ∈ SectionSet s D

def AsFormula : {n : ℕ} → Sentence U V Empty n → Bare L (Fin n)
  | _,.eq i j => .eq i j
  | _,.unary v i => .subst id (fun _ => i) (s.unary v)
  | _,.binary b i j => EdgeInstance (s.binary b) i j
  | _,.bit z => z.elim
  | _,.neg p => .neg (AsFormula p)
  | _,.conj p q => .conj (AsFormula p) (AsFormula q)
  | _,.ex p => .ex (I := Unit) (.subst id (Fin.cases (.inl ()) Sum.inr) (AsFormula p))

theorem row_formula (D : StructureOn L X) (p : Sentence U V Empty n) (a : Fin n → X) :
    Interp D (AsFormula s p) a ↔ Sat (RowFacts s D) p a := by
  induction p with
  | eq => exact Iff.rfl
  | unary => exact Iff.rfl
  | binary b i j => exact edge_instance D _ i j a
  | bit z => exact z.elim
  | neg _ ih => exact not_congr (ih a)
  | conj _ _ ih jh => exact and_congr (ih a) (jh a)
  | @ex n p ih =>
    let f : Fin (n+1) → Unit ⊕ Fin n := Fin.cases (.inl ()) Sum.inr
    have go (y : Unit → X) : Interp D (AsFormula s p) (Sum.elim y a ∘ f) ↔
        Sat (RowFacts s D) p (Fin.cons (y ()) a) := by
      rw [show Sum.elim y a ∘ f = Fin.cons (y ()) a from by
        funext i; cases i using Fin.cases <;> rfl]
      exact ih _
    exact ⟨fun ⟨v,h⟩ => ⟨_,(go v).mp h⟩,fun ⟨x,h⟩ => ⟨Point x,(go _).mpr h⟩⟩

variable [∀ i, Nonempty (W i)] (F : ∀ i, StructureOn L (W i)) (u : Ultrafilter I)

theorem pair_limit (p : Bare L TwoRoles) (x y : ∀ i, W i) :
    AtPair (LimitModel F u) p (LiftPoint u x) (LiftPoint u y) ↔
      Mean u fun i => AtPair (F i) p (x i) (y i) := by
  have eq : AtTwo (LiftPoint u x) (LiftPoint u y) =
      EmbedTuple u (fun i => AtTwo (x i) (y i)) := by funext i; cases i <;> rfl
  unfold AtPair
  rw [eq]
  exact limit_truth u p _ _ (fun z => z.elim) _

theorem section_limit (x : ∀ i, W i) :
    LiftPoint u x ∈ SectionSet s (LimitModel F u) ↔
      Mean u fun i => x i ∈ SectionSet s (F i) :=
  interp_limit (D := F) u s.distinguished (fun i => Point (x i))

theorem supported_limit (g : ∀ i, SupportedFacts s (F i)) :
    SupportedFacts s (LimitModel F u) := by
  have lift (x : Ultra u W) : LiftPoint u x.out = x := Quotient.out_eq _
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x
    rw [← lift x,pair_limit]
    intro h
    obtain ⟨i,t⟩ := Eventually.exists h
    exact (g i).1.1 _ t
  · intro x y
    rw [← lift x,← lift y,pair_limit,pair_limit]
    exact fun h => Eventually.mono h fun i e => (g i).1.2 _ _ e
  intro b x y
  rw [← lift x,← lift y]
  change AtPair _ _ (LiftPoint u x.out) (LiftPoint u y.out) → _
  rw [pair_limit,lift_equal,pair_limit,section_limit,section_limit]
  intro hit
  by_cases eq : Mean u fun i => x.out i = y.out i
  · exact Or.inl eq
  by_cases edge : Mean u fun i => AtPair (F i) s.edge (x.out i) (y.out i)
  · exact Or.inr (Or.inl edge)
  have h := Eventually.and hit (Eventually.and ((mean_neg _ _).mpr eq) ((mean_neg _ _).mpr edge))
  have t := Eventually.mono h fun i a => (((g i).2 b _ _ a.1).resolve_left a.2.1).resolve_left a.2.2
  exact Or.inr (Or.inr (eventually_and.mp t))

theorem sparse_limit {q : Bare L TwoRoles}
    (nd : ∀ r, ∃ k, ∀ i, ¬ CliqueMinor (AtPair (F i) q) r k) :
    ∀ r, ∃ k, ¬ CliqueMinor (AtPair (LimitModel F u) q) r k := by
  intro r
  obtain ⟨k,h⟩ := nd r
  refine ⟨k,fun m => ?_⟩
  have eq : EmbedTuple (W := W) u (I := Empty) (fun _ => Empty.elim) = Empty.elim :=
    funext fun i => i.elim
  have e := interp_limit (D := F) u (MinorFormula q r k) (fun _ => Empty.elim)
  rw [eq,minor_formula] at e
  obtain ⟨i,g⟩ := Eventually.exists (e.mp m)
  exact h i ((minor_formula _ _ _ _).mp g)

theorem probe_limit (p : Sentence U V Empty 2) (x y : ∀ i, W i) :
    ProbeAt (RowFacts s (LimitModel F u)) p (LiftPoint u x) (LiftPoint u y) ↔
      Mean u fun i => ProbeAt (RowFacts s (F i)) p (x i) (y i) := by
  let a : ∀ i, Fin 2 → W i := fun i => Fin.cons (x i) (Fin.cons (y i) Fin.elim0)
  have eq : EmbedTuple u a = Fin.cons (LiftPoint u x) (Fin.cons (LiftPoint u y) Fin.elim0) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases with
      | zero => rfl
      | succ j => exact j.elim0
  have t := interp_limit (D := F) u (AsFormula s p) a
  rw [eq,row_formula] at t
  exact t.trans (mean_congr _ fun i => row_formula s _ _ _)

end SparseFO
