module
public import SparseFO.FreezeScript

@[expose] public section
open Function Finset
namespace SparseFO
variable {P : Type} {M : Ink P → Type 1} {q k Q i : ℕ}
    {U : Finset ℕ} {F : GTest P}

/-- The finite palette for a split. Occurrences can be assigned separate
names, so no test for equality of column meanings is required. -/
structure CollectedScript (M : Ink P → Type 1) (q : ℕ) (U : Finset ℕ) (F : GTest P) where
  index : Type
  [finite : Fintype index]
  [comparison : DecidableEq index]
  meaning : index → Ink P
  source : ∀ j, M (meaning j)
  row : TestScript (ColumnRef meaning) q U F

def negateCollection (h : CollectedScript M q U F) :
    CollectedScript M q U (fun G S a => ¬ F G S a) :=
  @CollectedScript.mk _ _ _ _ _ h.index h.finite h.comparison h.meaning h.source (.neg h.row)

def enlargeCollection {V} (s : U ⊆ V) (h : CollectedScript M q U F) :
    CollectedScript M q V F :=
  @CollectedScript.mk _ _ _ _ _ h.index h.finite h.comparison h.meaning h.source (.enlarge s h.row)

def bindCollection {z} (s : z ∉ U) (h : CollectedScript M q (insert z U) F) :
    CollectedScript M (q+1) U (Quantify z F) :=
  @CollectedScript.mk _ _ _ _ _ h.index h.finite h.comparison h.meaning h.source (.ex s h.row)

def joinCollection {I : Type} [Fintype I] [DecidableEq I] {g : I → GTest P}
    (h : ∀ i, CollectedScript M q U (g i)) :
    CollectedScript M q U (fun G S a => ∀ i, g i G S a) :=
  letI : ∀ i, Fintype (h i).index := fun i => (h i).finite
  letI : ∀ i, DecidableEq (h i).index := fun i => (h i).comparison
  let m := fun z : Σ i, (h i).index => (h z.1).meaning z.2
  ⟨Σ i, (h i).index,m,fun z => (h z.1).source z.2,
    .all (F := g) fun i => widenScript (N := ColumnRef m)
      (fun _ u => ⟨⟨i,u.index⟩,u.correct⟩) (h i).row le_rfl⟩

def collectScript : {q : ℕ} → {U : Finset ℕ} → {F : GTest P} →
    TestScript M q U F → CollectedScript M q U F
  | _,_,_,.eq => ⟨Empty,Empty.elim,fun i => i.elim,.eq⟩
  | _,_,_,.adj => ⟨Empty,Empty.elim,fun i => i.elim,.adj⟩
  | _,_,_,.dist h => ⟨Empty,Empty.elim,fun i => i.elim,.dist h⟩
  | _,_,_,@TestScript.mark _ _ _ _ A m =>
    ⟨Unit,fun _ => A,fun _ => m,.mark ⟨(),rfl⟩⟩
  | _,_,_,.neg t => negateCollection (collectScript t)
  | _,_,_,.enlarge s t => enlargeCollection s (collectScript t)
  | _,_,_,.ex e t => bindCollection e (collectScript t)
  | _,_,_,@TestScript.all _ _ q U I fi de g t =>
    @joinCollection P M q U I fi de g (fun i => collectScript (t i))

variable {J : Type} {f : J → Ink P}

def childRequest (t : TestScript (ColumnRef f) Q {i} F) (z : Option (Fin k))
    (r : ReplyBits J k Q) :
    ChildScript f r Q (AtSlot z.isNone i)
      (fun B a => F B.G B.part (restored B (fun _ => z) a)) := by
  have e : AtSlot z.isNone i = freeAfter (fun _ => z) {i} := by
    cases z <;> simp [AtSlot,freeAfter]
  rw [e]
  exact freezeScript r t le_rfl _

def scriptedBank (t : TestScript (ColumnRef f) Q {i} F) (k : ℕ) :
    QueryBank f F Q k i where
  ask z r := (childRequest t z r).body
  ok z r := script_budget (childRequest t z r).tree (fun _ h => ⟨h.name,h.valid⟩)
  answers z r B e x := (childRequest t z r).law B e (fun _ => x)

end SparseFO
