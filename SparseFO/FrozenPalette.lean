module
public import SparseFO.ZClusterQueries

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {P J : Type} {q k Q : ℕ} {U V : Finset ℕ} {M : Ink P → Prop} {F : GTest P}

def InColumns (f : J → Ink P) (A : Ink P) := ∃ j, A = f j

/-- The column names and their meanings are fixed before seeing a graph. -/
theorem finite_columns (b : Budget M q U F) :
    ∃ J : Type, Finite J ∧ ∃ f : J → Ink P, (∀ j, M (f j)) ∧ Budget (InColumns f) q U F := by
  induction b with
  | eq => exact ⟨Empty,inferInstance,Empty.elim,fun i => i.elim,.eq⟩
  | adj => exact ⟨Empty,inferInstance,Empty.elim,fun i => i.elim,.adj⟩
  | dist h => exact ⟨Empty,inferInstance,Empty.elim,fun i => i.elim,.dist h⟩
  | @mark _ _ A h => exact ⟨Unit,inferInstance,fun _ => A,fun _ => h,.mark ⟨(),rfl⟩⟩
  | neg _ ih =>
    obtain ⟨I,t,g,h,p⟩ := ih; exact ⟨I,t,g,h,.neg p⟩
  | enlarge sub _ ih =>
    obtain ⟨I,t,g,h,p⟩ := ih; exact ⟨I,t,g,h,.enlarge sub p⟩
  | ex fresh _ ih =>
    obtain ⟨I,t,g,h,p⟩ := ih; exact ⟨I,t,g,h,.ex fresh p⟩
  | @all _ _ I _ _ _ ih =>
    choose J t v using ih
    choose f h g using v
    let _ : ∀ i, Fintype (J i) := fun i => @Fintype.ofFinite _ (t i)
    let _ := Fintype.ofFinite I
    refine ⟨Σ i, J i,inferInstance,fun z => f z.1 z.2,fun z => h _ _,.all fun i =>
      budget_raise (g i) ?_ le_rfl⟩
    rintro _ ⟨j,rfl⟩; exact ⟨⟨i,j⟩,rfl⟩

inductive Frozen (J : Type) (k Q : ℕ) where
  | old : J → Frozen J k Q
  | member : Frozen J k Q
  | same : Fin k → Frozen J k Q
  | neighbor : Fin k → Frozen J k Q
  | ball : Fin k → Fin (Span Q+1) → Frozen J k Q
  deriving Fintype

/-- The deletion list need not be disjoint from earlier removals.
Membership in the cluster is tested separately. -/
structure Patch (P : Type) (k : ℕ) where
  G : Canvas P
  part : G.X → Prop
  gone : Fin k → G.X

variable (f : J → Ink P) (B : Patch P k)

def removedSet := univ.image B.gone

def freezeColumn : Frozen J k Q → B.G.X → Prop
  | .old j => f j B.G
  | .member => B.part
  | .same z => fun y => y = B.gone z
  | .neighbor z => fun y => B.G.E y (B.gone z)
  | .ball z r => fun y => Within B.G.E B.part y r.val (B.gone z)

def residualCanvas (Q : ℕ) : Canvas (Frozen J k Q) :=
  ⟨B.G.X,B.G.E,B.G.simple,fun x => B.part x ∧ x ∉ removedSet B,freezeColumn f B⟩

abbrev RepliesAt (J : Type) (k Q : ℕ) := Frozen J k Q → Fin k → Prop

def frozenReplies (Q : ℕ) : RepliesAt J k Q := fun u z => freezeColumn f B u (B.gone z)

def restored (ρ : ℕ → Option (Fin k)) (a : ℕ → B.G.X) (i : ℕ) :=
  (ρ i).elim (a i) B.gone

theorem restored_update (ρ : ℕ → Option (Fin k)) (a : ℕ → B.G.X)
    (i : ℕ) (v : Option (Fin k)) (x : B.G.X) :
    restored B (update ρ i v) (update a i x) = update (restored B ρ a) i (v.elim x B.gone) := by
  funext j
  by_cases e : j = i
  · cases v <;> simp [restored,e]
  simp [restored,update_of_ne e]

theorem removed_iff (x : B.G.X) : x ∈ removedSet B ↔ ∃ z, B.gone z = x := by
  simp [removedSet]

theorem removed_some (g : B.G.X → Prop) :
    (∃ y : ↥(removedSet B), g y) ↔ ∃ z, g (B.gone z) := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨z,e⟩ := (removed_iff B _).mp y.property
    exact ⟨z,e.symm ▸ h⟩
  exact fun ⟨z,h⟩ => ⟨⟨_,(removed_iff B _).mpr ⟨z,rfl⟩⟩,h⟩

end
end SparseFO
