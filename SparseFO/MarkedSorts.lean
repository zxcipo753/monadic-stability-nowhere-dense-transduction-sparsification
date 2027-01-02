module
public import SparseFO.JointExpansion

@[expose] public section
open Filter Function
open scoped Classical
namespace SparseFO

variable {L T V : ℕ → Type} {K : Structures L} {X P Q I J A : Type}

def RenameRel (σ : ∀ n, L n → T n) : {P I : Type} → RealFO L P I → RealFO T P I
  | _,_,.eq i j => .eq i j
  | _,_,.atom r v => .atom (σ _ r) v
  | _,_,.mark q i => .mark q i
  | _,_,.neg p => .neg (RenameRel σ p)
  | _,_,.conj p q => .conj (RenameRel σ p) (RenameRel σ q)
  | _,_,@RealFO.allOf _ _ _ J _ f => .allOf (fun i : J => RenameRel σ (f i))
  | _,_,@RealFO.ex _ _ _ J _ p => .ex (I := J) (RenameRel σ p)
  | _,_,.subst g f p => .subst g f (RenameRel σ p)

theorem rename_rel {D : StructureOn L X} {E : StructureOn T X} {σ : ∀ n, L n → T n}
    (g : ∀ n r v, E n (σ n r) v ↔ D n r v) (p : RealFO L P I) (m : P → Finset X)
    (a : I → X) : RealSat E (RenameRel σ p) m a ↔ RealSat D p m a := by
  induction p with
  | eq | mark => exact Iff.rfl
  | atom => exact g _ _ _
  | neg _ ih => exact not_congr (ih _ a)
  | conj _ _ ih jh => exact and_congr (ih _ a) (jh _ a)
  | allOf _ ih => exact forall_congr' fun i => ih i _ a
  | ex _ ih => exact exists_congr fun y => ih _ (Sum.elim y a)
  | subst t f _ ih => exact ih (m ∘ t) (a ∘ f)

def InputColors (K : Structures L) (P : Type) : Structures (ColorLang L P) :=
  fun X E => ∃ D m, K X D ∧ E = Colored D m

def Together (L : ℕ → Type) (P Q : Type) (n : ℕ) :
    ColorLang (ColorLang L P) Q n → ColorLang L (P ⊕ Q) n
  | .inl (.inl r) => .inl r
  | .inl (.inr (p,i)) => .inr (.inl p,i)
  | .inr (q,i) => .inr (.inr q,i)

theorem input_colors [∀ n, Countable (L n)] [Finite P] (low : SingletonBounds K) :
    SingletonBounds (InputColors K P) := by
  intro Q _ f
  have hist (W : TrialStage → Type) [ne : ∀ s, Nonempty (W s)]
      (D : ∀ s, StructureOn L (W s)) (mem : ∀ s, K _ (D s))
      (u : Ultrafilter TrialPlace) (_ : IndexLaw u) : ComponentTheory (HistoryModel D u) := by
    obtain ⟨h,sub⟩ := stable_envelope low
    exact real_theory (gamma_bounds h) (gamma_limit (W := FamilyAt W) (D := fun w => D w.stage)
      u (fun w => sub _ _ (ne w.stage) (mem w.stage)))
  obtain ⟨n,h⟩ := joint_marking hist (RenameRel (Together L P Q) (AsPair f))
  refine ⟨n,?_⟩
  rintro X _ ⟨D,m,k,rfl⟩ c ⟨a,b,t⟩
  let marks := fun i => (c i : Set X)
  let F := Colored D (Sum.elim m marks)
  have g : ∀ n r v, F n (Together L P Q n r) v ↔ Colored (Colored D m) marks n r v := by
    rintro _ ((_|⟨_,_⟩)|⟨_,_⟩) _ <;> exact Iff.rfl
  exact h _ _ k (Sum.elim m marks) ⟨fun i => a i 0,fun j => b j 0,
    fun i j => (rename_rel g (AsPair f) (fun _ => ∅) _).trans
      ((as_pair _ c f _ _).trans (t i j))⟩

/-- The real input may have arbitrary initial colors. The output is a
reduct of the full interpretation. The last palette is arbitrary on
all output elements, including quotient points. -/
theorem marked_sorts [∀ n, Countable (L n)] [∀ n, Countable (T n)]
    [Finite A] [Finite J] [Finite P] [Finite Q]
    (low : SingletonBounds K) (p : SortCodes (ColorLang L P) T A)
    (a : J → SortRule T) (σ : ∀ n, V n → T n) (H : Structures V) (b : ℕ)
    (gen : ∀ X D, H X D → (∀ v : Fin b → X, ¬ Injective v) ∨
      ∃ E, GeneratedSorts (InputColors K P) p a X E ∧ ∀ n r v, E n (σ n r) v ↔ D n r v)
    (f : Bare (ColorLang V Q) TwoRoles) :
    ∃ n, ∀ X D, H X D → ∀ m : Q → Set X, ¬ Ladder (AtPair (Colored D m) f) n := by
  let S := GeneratedSorts (InputColors K P) p a
  let τ : ∀ n, ColorLang V Q n → ColorLang T Q n := fun n => Sum.map (σ n) id
  obtain ⟨n,h⟩ := joint_expansion p a (input_colors low) S b (fun _ _ g => Or.inr g)
    (RenameRel τ f)
  refine ⟨max b n,?_⟩
  intro X D k m lad
  rcases gen _ _ k with sm|⟨E,mem,t⟩
  · obtain ⟨x,y,g⟩ := truncate_ladder (le_max_left _ _) lad
    exact sm x (ladder_injective g)
  have g : ∀ n r v, Colored E m n (τ n r) v ↔ Colored D m n r v := by
    rintro _ (r|r) v
    · exact t _ _ _
    exact Iff.rfl
  obtain ⟨x,y,hit⟩ := truncate_ladder (le_max_right _ _) lad
  exact h _ _ mem m ⟨x,y,fun i j =>
    (rename_rel g f (fun _ => ∅) (AtTwo (x i) (y j))).trans (hit i j)⟩

end SparseFO
