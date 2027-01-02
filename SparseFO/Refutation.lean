module
public import SparseFO.Ground
public import SparseFO.Enumeration

@[expose] public section
namespace SparseFO

variable {T : ℕ → Option FormulaCode} {e : Assignment}

def SatisfiesGround (T : ℕ → Option FormulaCode) (e : Assignment) :=
  ∀ i, RunBits e (GroundTest T i) = true

def TermSetoid (h : SatisfiesGround T e) : Setoid Ground where
  r x y := e (.eq x y) = true
  iseqv := by
    refine ⟨fun x => h (.refl x),?_,?_⟩
    · intro x y a
      exact (run_imp e _ _).mp (h (.flip x y)) a
    intro x y z a b
    apply (run_imp e _ _).mp (h (.chain x y z))
    rw [RunBits,Bool.and_eq_true]
    exact ⟨a,b⟩

abbrev TermClass (h : SatisfiesGround T e) := Quotient (TermSetoid h)

def ClassOf (h : SatisfiesGround T e) := Quotient.mk (TermSetoid h)

theorem class_equal (h : SatisfiesGround T e) (x y) :
    e (.eq x y) = true ↔ ClassOf h x = ClassOf h y :=
  ⟨fun a => Quotient.sound a,fun a => Quotient.exact a⟩

noncomputable def TermModel (h : SatisfiesGround T e) : CountModel (TermClass h) where
  point := ClassOf h .seed
  func f v := ClassOf h (ApplyName (.inl f) (v.map Quotient.out))
  pred r v := e (.rel r (v.map Quotient.out)) = true

theorem canonical_args (h : SatisfiesGround T e) (l : List Ground) :
    RunBits e (Equations l ((l.map (ClassOf h)).map Quotient.out)) = true := by
  rw [equations_correct _ _ (class_equal h),List.map_map]
  have eq : ClassOf h ∘ Quotient.out = id := funext Quotient.out_eq
  rw [eq,List.map_id]

theorem term_func (h : SatisfiesGround T e) (f : ℕ) (l : List Ground) :
    ClassOf h (ApplyName (.inl f) l) = (TermModel h).func f (l.map (ClassOf h)) := by
  apply (class_equal h _ _).mp
  exact (run_imp e _ _).mp (h (.func (.inl f) l _)) (canonical_args h l)

theorem term_pred (h : SatisfiesGround T e) (f : ℕ) (l : List Ground) :
    e (.rel f l) = true ↔ (TermModel h).pred f (l.map (ClassOf h)) := by
  exact (run_same e _ _).mp ((run_imp e _ _).mp (h (.pred f l _)) (canonical_args h l))

theorem truth_ground (h : SatisfiesGround T e) (p : FormulaCode) (v : List Ground) :
    e (.sat p v) = true ↔ CodeSat (TermModel h) p (v.map (ClassOf h)) := by
  induction p generalizing v with
  | eq i j =>
    apply Iff.trans ((run_same e _ _).mp (h (.step (.eq i j) v)))
    rw [SemanticStep,RunBits,class_equal h,map_lookup (ClassOf h),map_lookup (ClassOf h)]
    rfl
  | rel r l =>
    apply Iff.trans ((run_same e _ _).mp (h (.step (.rel r l) v)))
    rw [SemanticStep,RunBits,term_pred h,map_args]
    rfl
  | bind f l p ih =>
    apply Iff.trans ((run_same e _ _).mp (h (.step (.bind f l p) v)))
    rw [SemanticStep,RunBits,ih,List.map_cons,term_func,map_args]
    rfl
  | neg p ih =>
    apply Iff.trans ((run_same e _ _).mp (h (.step (.neg p) v)))
    rw [CodeSat,← ih,SemanticStep,RunBits,RunBits]
    simp
  | both p q ih jh =>
    apply Iff.trans ((run_same e _ _).mp (h (.step (.both p q) v)))
    simp only [SemanticStep,RunBits,Bool.and_eq_true,ih,jh,CodeSat]
  | ex p ih =>
    constructor
    · intro a
      have b := (run_same e _ _).mp (h (.step (.ex p) v)) |>.mp a
      exact ⟨ClassOf h (ApplyName (.inr p) v),(ih _).mp b⟩
    · rintro ⟨x,hx⟩
      apply (run_imp e _ _).mp (h (.witness p v x.out))
      apply (ih _).mpr
      rw [List.map_cons,show ClassOf h x.out = x from Quotient.out_eq x]
      exact hx

theorem ground_model (h : SatisfiesGround T e) : HasModel T := by
  refine ⟨TermClass h,TermModel h,fun i p hp => (truth_ground h p []).mp ?_⟩
  have work := h (.input i)
  rw [GroundTest,hp] at work
  exact work

def SearchFails (T : ℕ → Option FormulaCode) (n : ℕ) :=
  !(BitSearch (CheckPrefix (GroundTest T) n))

theorem ground_refutation (T : ℕ → Option FormulaCode) :
    ¬ HasModel T ↔ ∃ n, SearchFails T n = true := by
  have eq : HasModel T ↔ ∃ e, SatisfiesGround T e := by
    constructor
    · rintro ⟨_,D,h⟩
      exact ⟨ModelBits D,model_ground D h⟩
    rintro ⟨_,h⟩
    exact ground_model h
  rw [eq]
  simp only [SearchFails,Bool.not_eq_true']
  exact finite_search (GroundTest T)

def RuleIndex : InstanceCode → ℕ
  | .input i => i
  | _ => 0

theorem finite_subtheory (T : ℕ → Option FormulaCode) (bad : ¬ HasModel T) :
    ∃ F : Finset ℕ, ¬ HasModel (fun i => if i ∈ F then T i else none) := by
  have unsat : ¬ ∃ e, SatisfiesGround T e := fun ⟨_,h⟩ => bad (ground_model h)
  obtain ⟨S,h⟩ := finite_failure (GroundTest T) unsat
  let F := S.image RuleIndex
  let T' := fun i => if i ∈ F then T i else none
  refine ⟨F,?_⟩
  rintro ⟨_,D,d⟩
  apply h
  refine ⟨ModelBits D,fun i hi => ?_⟩
  have eq : GroundTest T i = GroundTest T' i := by
    cases i with
    | input n =>
      have inside : n ∈ F := Finset.mem_image.mpr ⟨_,hi,rfl⟩
      simp [T',GroundTest,inside]
    | _ => rfl
  rw [eq]
  exact model_ground D d i

end SparseFO
