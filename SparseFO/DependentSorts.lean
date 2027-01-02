module
public import SparseFO.DependenceMatrices
public import SparseFO.LargePattern

@[expose] public section
open Function Filter
open scoped Classical
namespace SparseFO
variable {L T V : ℕ → Type} {A J P Q X I : Type} {K : Structures L}

def MergeColors : {Q I : Type} → RealFO (ColorLang L P) Q I → RealFO L (P ⊕ Q) I
  | _,_,.eq i j => .eq i j
  | _,_,.atom (.inl r) v => .atom r v
  | _,_,.atom (.inr (p,i)) v => .mark (.inl p) (v i)
  | _,_,.mark q i => .mark (.inr q) i
  | _,_,.neg f => .neg (MergeColors f)
  | _,_,.conj f g => .conj (MergeColors f) (MergeColors g)
  | _,_,@RealFO.allOf _ _ _ B _ f => .allOf (fun i : B => MergeColors (f i))
  | _,_,@RealFO.ex _ _ _ B _ f => .ex (I := B) (MergeColors f)
  | _,_,.subst g v f => .subst (Sum.map id g) v (MergeColors f)

theorem merge_colors (D : StructureOn L X) (m : P → Finset X)
    (f : RealFO (ColorLang L P) Q I) (c : Q → Finset X) (a : I → X) :
    RealSat D (MergeColors f) (Sum.elim m c) a ↔
    RealSat (Colored D (fun i => (m i : Set X))) f c a := by
  induction f with
  | eq | mark => exact Iff.rfl
  | atom r v => rcases r with r|⟨p,i⟩ <;> exact Iff.rfl
  | neg _ ih => exact not_congr (ih c a)
  | conj _ _ ih jh => exact and_congr (ih c a) (jh c a)
  | allOf _ ih => exact forall_congr' fun i => ih i c a
  | ex _ ih => exact exists_congr fun v => ih c (Sum.elim v a)
  | subst g v _ ih =>
    rw [MergeColors,RealSat,show Sum.elim m c ∘ Sum.map id g = Sum.elim m (c ∘ g) by
      funext i; cases i <;> rfl]
    exact ih _ _

theorem dependence_colors [Finite P] (dep : MonadicallyDependent K) :
    MatrixLow (FiniteInputs (InputColors K P)) 1 1 := by
  intro Q _ f
  obtain ⟨d,h⟩ := dependent_matrices dep _ (MergeColors f)
  refine ⟨d,?_⟩
  rintro X _ ⟨⟨D,m,k,rfl⟩,fin⟩ c ⟨a,b,t⟩
  let n := fun i => (Set.toFinite (m i)).toFinset
  have e : (fun i => (n i : Set X)) = m := by funext i; simp [n]
  apply h X D ⟨k,fin⟩ (Sum.elim n c)
  refine ⟨a,b,fun i j => (merge_colors D n f c _).trans ?_⟩
  rw [e]
  exact t _ _

theorem generated_omission [Finite A] [Finite J] [∀ n, Countable (T n)]
    (low : MatrixLow K 1 1) (p : SortCodes L T A) (a : J → SortRule T) :
    MatrixLow (GeneratedSorts K p a) 1 1 := by
  intro Q _ f
  by_contra fail
  have stages (s : Pattern) : ∃ (X : Type) (_ : Nonempty X)
      (E : StructureOn T X), GeneratedSorts K p a _ E ∧
      ∃ (m : Q → Set X) (u : Fin s.l → X) (v : Fin s.r → X),
      ∀ i j, AtPair (Colored E m) (AsPair f) (u i) (v j) ↔ s.bit i j = true := by
    obtain ⟨X,D,k,M,x,y,t⟩ := matrix_unbounded fail
      (fun (i : Option (Fin s.l)) (j : Fin s.r) => ∃ z, i = some z ∧ s.bit z j = true)
    exact ⟨X,⟨x none 0⟩,D,k,fun i => (M i : Set X),fun i => x (some i) 0,fun j => y j 0,
      fun i j => (as_pair D M f _ _).trans ((t _ _).trans (by simp))⟩
  choose W ne E gen m x y hit using stages
  unfold GeneratedSorts at gen
  choose Y D q g mem ok cov using gen
  let _ : ∀ s, Nonempty (W s) := ne
  obtain ⟨C,code⟩ := marked_records T (AsPair f)
  obtain ⟨H,G,lh,lg,r,b,c,rich,zero,matchbit⟩ := large_pattern C
  let _ : Nonempty G := ⟨c ∅⟩
  let _ : Nonempty (LeftAxis H) := ⟨Initial 0⟩
  obtain ⟨U,law⟩ := bip_limit r
  let S := BipPlace H G
  let _ : ∀ w : S, Nonempty (BipFamily W w) := fun w => ne w.stage
  let _ : ∀ w : S, Nonempty (BipFamily Y w) := fun w => ⟨g w.stage (ne w.stage).some⟩
  let _ : Nonempty (BipUniverse W U) := ⟨RowPoint U x (Initial 0)⟩
  let F := BipModel E U
  let Z := LiftCode (W := BipFamily Y) (X := BipFamily W) U (fun w => q w.stage)
  have pres := presents_limit (W := BipFamily Y) (X := BipFamily W) U (fun w => ok w.stage)
  have avoids := omit_limit (W := BipFamily Y) U (fun w => D w.stage) low (fun w => mem w.stage)
  have covers (z) : ∃ d, ByRule F Z d z := by
    obtain ⟨j,t⟩ := (finite_mean_exists U
      (fun j w => ByRule (E w.stage) (q w.stage) (a j) (z.out w))).mpr
      (Eventually.of_forall fun w => cov w.stage (z.out w))
    refine ⟨a j,?_⟩
    have h := rules_limit (W := BipFamily Y) (X := BipFamily W) (a j) z.out t
    rwa [show LiftPoint U z.out = z from Quotient.out_eq _] at h
  let E' := fun s => Colored (E s) (m s)
  have colors : UnaryExtension F (BipModel E' U) := by
    unfold BipModel E'
    rw [colored_limit]
    exact color_extension _ _
  apply matching_clash pres avoids covers (bip_past_elementary E U) rich zero b c matchbit
    (RowPoint U x) (ColPoint U y) (fun i => ⟨i+1,fun s t => x s (t (Fin.last i)),rfl⟩)
    (bip_invariant E law zero x y) colors code
  intro i j
  exact (pair_limit (W := BipFamily W) (fun w => E' w.stage) U (AsPair f)
    (fun w => x w.stage (w.row i)) (fun w => y w.stage (w.col j))).trans
    ((mean_congr U fun w => hit w.stage _ _).trans (law.bits i j))

/-- Arbitrary output reducts and bounded exceptional sizes are permitted.
All arbitrary marks on the resulting union are quantified by the conclusion. -/
theorem dependent_sorts [Finite P] [Finite A] [Finite J] [∀ n, Countable (T n)]
    (dep : MonadicallyDependent K) (p : SortCodes (ColorLang L P) T A)
    (a : J → SortRule T) (σ : ∀ n, V n → T n) (H : Structures V) (b : ℕ)
    (gen : ∀ X D, H X D → (∀ v : Fin b → X, ¬ Injective v) ∨
      ∃ E, GeneratedSorts (InputColors K P) p a X E ∧ ∀ n r v, E n (σ n r) v ↔ D n r v) :
    MonadicallyDependent H := by
  apply matrices_dependent
  intro Q _ f
  obtain ⟨d,h⟩ := generated_omission (dependence_colors dep) p a Q (RenameRel σ f)
  refine ⟨max b d,?_⟩
  rintro X D ⟨k,fin⟩ m t
  rcases gen _ _ k with sm|⟨E,⟨W,F,q,g,mem,ok,cov⟩,e⟩
  · obtain ⟨u,v,z⟩ := from_shreds t (fun i j : Fin b => i ≤ j)
      (Fin.castLE (le_max_left b d)) (fun _ _ a => Fin.ext (congrArg (@Fin.val (max b d)) a))
    apply sm (fun i => u i 0)
    intro i j eq
    exact ladder_injective z (show u i = u j from funext fun w => by
      rw [Subsingleton.elim w 0]; exact eq)
  have sur : Surjective g := by
    intro w
    obtain ⟨v,e'⟩ := ok.up.onto w
    exact ⟨v (),e'⟩
  apply h X E ⟨W,F,q,g,⟨mem,Finite.of_surjective g sur⟩,ok,cov⟩ m
  obtain ⟨u,v,z⟩ := shrink_shreds t (le_max_right b d)
  exact ⟨u,v,fun i j => (rename_rel e f m _).trans (z i j)⟩

end SparseFO
