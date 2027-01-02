module
public import SparseFO.InterpretedCodes

@[expose] public section
open Filter Function Finset
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {A J P : Type} {K : Structures L}

def GeneratedSorts (K : Structures L) (p : SortCodes L T A) (a : J → SortRule T) :
    Structures T := fun X E =>
  ∃ (W : Type) (D : StructureOn L W) (q : (A → W) → X) (r : X → W),
    K W D ∧ Presents p D E q r ∧ ∀ x, ∃ j, ByRule E q (a j) x

theorem stable_envelope (low : SingletonBounds K) :
    ∃ h : LadderBook L, ∀ W D, Nonempty W → K W D → Gamma h W D := by
  let h : LadderBook L := fun P _ f => (low P f).choose
  refine ⟨h,fun W D ne mem => ⟨ne,?_⟩⟩
  rintro P _ f m ⟨a,b,g⟩
  exact (low P f).choose_spec W D mem m ⟨a ∘ Fin.castSucc,b ∘ Fin.castSucc,
    fun i j => (g _ _).trans Fin.castSucc_le_castSucc_iff⟩

variable (p : SortCodes L T A) (a : J → SortRule T)

theorem sorts_closed [Finite A] [Finite J] (h : LadderBook L) :
    LimitClosed (GeneratedSorts (Gamma h) p a) := by
  intro I X ne E m u
  unfold GeneratedSorts at m
  choose W D q r mem e good using m
  let _ : ∀ i, Nonempty (W i) := fun i => (mem i).1
  refine ⟨_,_,_,_,gamma_limit u mem,presents_limit u e,?_⟩
  intro x
  obtain ⟨j,t⟩ := (finite_mean_exists u (fun j i => ByRule (E i) (q i) (a j) (x.out i))).mpr
    (Eventually.of_forall fun i => good i (x.out i))
  refine ⟨j,?_⟩
  have b := rules_limit (a j) x.out t
  rwa [show LiftPoint u x.out = x from Quotient.out_eq _] at b

theorem sorts_history [Finite A] [Finite J] (low : SingletonBounds K)
    (W : TrialStage → Type) [ne : ∀ s, Nonempty (W s)]
    (E : ∀ s, StructureOn T (W s)) (mem : ∀ s, GeneratedSorts K p a _ (E s))
    (u : Ultrafilter TrialPlace) : ComponentTheory (HistoryModel E u) := by
  obtain ⟨h,sub⟩ := stable_envelope low
  let F := GeneratedSorts (Gamma h) p a
  have incl (s) : F _ (E s) := by
    obtain ⟨Y,D,q,r,k,g,b⟩ := mem s
    exact ⟨Y,D,q,r,sub _ _ ⟨r (ne s).some⟩ k,g,b⟩
  let _ : ∀ w : TrialPlace, Nonempty (FamilyAt W w) := fun w => ne w.stage
  have closed : LimitClosed F := sorts_closed p a h
  have hist : F _ (HistoryModel E u) :=
    closed (W := FamilyAt W) (fun w => E w.stage) (fun w => incl w.stage) u
  apply chart_theory
  intro X G en M el
  obtain ⟨Y,D,q,r,m,g,b⟩ := limit_enlargement closed hist en
  exact ⟨L,Y,m.1,Gamma h,D,r '' M,CodesChart g M,gamma_bounds _,m,codes_elementary g el,
    codes_interpreted g el fun x => by obtain ⟨j,t⟩ := b x; exact ⟨_,t⟩⟩

theorem truncate_ladder {X Y : Type} {R : X → Y → Prop} {m n : ℕ} (le : m ≤ n)
    (h : Ladder R n) : Ladder R m := by
  obtain ⟨x,y,g⟩ := h
  exact ⟨x ∘ Fin.castLE le,y ∘ Fin.castLE le,fun i j => (g _ _).trans
    (show Fin.castLE le i ≤ Fin.castLE le j ↔ i ≤ j from Iff.rfl)⟩

/-- The subclass is unrestricted. Only its input structures need carry
the fixed formulas and presentations. A uniformly bounded exception
covers empty and one-element real universes with separate tags. -/
theorem joint_expansion [Finite A] [Finite J] [∀ n, Countable (T n)]
    (low : SingletonBounds K) (H : Structures T) (b : ℕ)
    (gen : ∀ X E, H X E → (∀ v : Fin b → X, ¬ Injective v) ∨ GeneratedSorts K p a X E)
    [Finite P] (f : Bare (ColorLang T P) TwoRoles) :
    ∃ n, ∀ X E, H X E → ∀ m : P → Set X, ¬ Ladder (AtPair (Colored E m) f) n := by
  obtain ⟨n,t⟩ := joint_marking (K := GeneratedSorts K p a)
    (fun W _ E mem u _ => sorts_history p a low W E mem u) f
  refine ⟨max b n,?_⟩
  intro X E h m lad
  rcases gen _ _ h with sm|good
  · obtain ⟨x,y,g⟩ := truncate_ladder (le_max_left _ _) lad
    exact sm x (ladder_injective g)
  exact t _ _ good m (truncate_ladder (le_max_right _ _) lad)

end SparseFO
