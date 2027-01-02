module
public import SparseFO.Circuit
@[expose] public section


namespace SparseFO

/-- Numbered symbols of every arity. A function occurrence binds its
value as a new variable, so nested terms use successive bindings.
Index zero is the most recently bound variable. -/
inductive FormulaCode where
  | eq : ℕ → ℕ → FormulaCode
  | rel : ℕ → List ℕ → FormulaCode
  | bind : ℕ → List ℕ → FormulaCode → FormulaCode
  | neg : FormulaCode → FormulaCode
  | both : FormulaCode → FormulaCode → FormulaCode
  | ex : FormulaCode → FormulaCode
  deriving DecidableEq

structure CountModel (X : Type) where
  point : X
  func : ℕ → List X → X
  pred : ℕ → List X → Prop

variable {X Y : Type}

def Lookup (d : X) (v : List X) (i : ℕ) := (v[i]?).getD d

def ArgsAt (d : X) (v : List X) (l : List ℕ) := l.map (Lookup d v)

def CodeSat (D : CountModel X) : FormulaCode → List X → Prop
  | .eq i j,v => Lookup D.point v i = Lookup D.point v j
  | .rel r l,v => D.pred r (ArgsAt D.point v l)
  | .bind f l p,v => CodeSat D p (D.func f (ArgsAt D.point v l) :: v)
  | .neg p,v => ¬ CodeSat D p v
  | .both p q,v => CodeSat D p v ∧ CodeSat D q v
  | .ex p,v => ∃ x, CodeSat D p (x :: v)

def HasModel (T : ℕ → Option FormulaCode) :=
  ∃ (X : Type) (D : CountModel X), ∀ i p, T i = some p → CodeSat D p []

abbrev FunctionName := ℕ ⊕ FormulaCode

/-- A seed constant, applications and finite argument spines. Extra
ground constants denoted by spines have no imposed identifications. -/
inductive Ground where
  | seed
  | call : FunctionName → Ground → Ground
  | pair : Ground → Ground → Ground
  deriving DecidableEq

def Pack : List Ground → Ground
  | [] => .seed
  | a :: t => .pair a (Pack t)

def ApplyName (f : FunctionName) (v : List Ground) := Ground.call f (Pack v)

inductive GroundBit where
  | eq : Ground → Ground → GroundBit
  | rel : ℕ → List Ground → GroundBit
  | sat : FormulaCode → List Ground → GroundBit
  deriving DecidableEq

abbrev Check := Circuit GroundBit
abbrev Assignment := GroundBit → Bool

def Equations : List Ground → List Ground → Check
  | [],[] => .truth
  | x::l,y::r => .both (.atom (.eq x y)) (Equations l r)
  | _,_ => .neg .truth

theorem equations_correct (e : Assignment) (f : Ground → X)
    (eq : ∀ x y, e (.eq x y) = true ↔ f x = f y) (l r : List Ground) :
    RunBits e (Equations l r) = true ↔ l.map f = r.map f := by
  induction l generalizing r with
  | nil => cases r <;> simp [RunBits,Equations]
  | cons x l ih => cases r <;> simp [Equations,RunBits,eq,ih]

def SemanticStep (v : List Ground) : FormulaCode → Check
  | .eq i j => .atom (.eq (Lookup .seed v i) (Lookup .seed v j))
  | .rel r l => .atom (.rel r (ArgsAt .seed v l))
  | .bind f l p => .atom (.sat p (ApplyName (.inl f) (ArgsAt .seed v l) :: v))
  | .neg p => .neg (.atom (.sat p v))
  | .both p q => .both (.atom (.sat p v)) (.atom (.sat q v))
  | .ex p => .atom (.sat p (ApplyName (.inr p) v :: v))

inductive InstanceCode where
  | input : ℕ → InstanceCode
  | refl : Ground → InstanceCode
  | flip : Ground → Ground → InstanceCode
  | chain : Ground → Ground → Ground → InstanceCode
  | func : FunctionName → List Ground → List Ground → InstanceCode
  | pred : ℕ → List Ground → List Ground → InstanceCode
  | step : FormulaCode → List Ground → InstanceCode
  | witness : FormulaCode → List Ground → Ground → InstanceCode

def GroundTest (T : ℕ → Option FormulaCode) : InstanceCode → Check
  | .input i => ((T i).map (fun p => Circuit.atom (.sat p []))).getD .truth
  | .refl x => .atom (.eq x x)
  | .flip x y => ImpliesBits (.atom (.eq x y)) (.atom (.eq y x))
  | .chain x y z => ImpliesBits (.both (.atom (.eq x y)) (.atom (.eq y z))) (.atom (.eq x z))
  | .func f l r => ImpliesBits (Equations l r) (.atom (.eq (ApplyName f l) (ApplyName f r)))
  | .pred f l r => ImpliesBits (Equations l r)
      (SameBits (.atom (.rel f l)) (.atom (.rel f r)))
  | .step p v => SameBits (.atom (.sat p v)) (SemanticStep v p)
  | .witness p v x => ImpliesBits (.atom (.sat p (x::v))) (.atom (.sat (.ex p) v))

theorem map_lookup (f : X → Y) (a : X) (v : List X) (i : ℕ) :
    f (Lookup a v i) = Lookup (f a) (v.map f) i := by
  unfold Lookup
  rw [List.getElem?_map]
  cases v[i]? <;> rfl

theorem map_args (f : X → Y) (a : X) (v : List X) (l : List ℕ) :
    (ArgsAt a v l).map f = ArgsAt (f a) (v.map f) l := by
  unfold ArgsAt
  rw [List.map_map]
  exact List.map_congr_left (fun i _ => map_lookup f a v i)

noncomputable def WitnessValue (D : CountModel X) (p : FormulaCode) (v : List X) : X := by
  classical
  exact if h : ∃ x, CodeSat D p (x::v) then Classical.choose h else D.point

theorem witness_value (D : CountModel X) (p : FormulaCode) (v : List X) :
    CodeSat D (.ex p) v ↔ CodeSat D p (WitnessValue D p v :: v) := by
  constructor
  · intro h
    unfold WitnessValue
    rw [dite_eq_left (show ∃ x, CodeSat D p (x::v) from h)]
    exact Classical.choose_spec h
  exact fun h => ⟨_,h⟩

noncomputable def NameValue (D : CountModel X) : Ground → X × List X
  | .seed => (D.point,[])
  | .pair x t => (D.point,(NameValue D x).1 :: (NameValue D t).2)
  | .call f t => (Sum.elim D.func (WitnessValue D) f (NameValue D t).2,[])

noncomputable def Denote (D : CountModel X) (x : Ground) := (NameValue D x).1

theorem pack_value (D : CountModel X) (l : List Ground) :
    (NameValue D (Pack l)).2 = l.map (Denote D) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [Pack,NameValue,ih,List.map_cons,Denote]

theorem denote_call (D : CountModel X) (f : FunctionName) (l : List Ground) :
    Denote D (ApplyName f l) = Sum.elim D.func (WitnessValue D) f (l.map (Denote D)) := by
  simp only [ApplyName,Denote,NameValue,pack_value]

noncomputable def ModelBits (D : CountModel X) (a : GroundBit) : Bool := by
  classical
  exact match a with
    | .eq x y => decide (Denote D x = Denote D y)
    | .rel r v => decide (D.pred r (v.map (Denote D)))
    | .sat p v => decide (CodeSat D p (v.map (Denote D)))

theorem value_eq (D : CountModel X) (x y : Ground) :
    ModelBits D (.eq x y) = true ↔ Denote D x = Denote D y := by simp [ModelBits]

theorem value_rel (D : CountModel X) (f : ℕ) (l : List Ground) :
    ModelBits D (.rel f l) = true ↔ D.pred f (l.map (Denote D)) := by simp [ModelBits]

theorem value_sat (D : CountModel X) (p : FormulaCode) (v : List Ground) :
    ModelBits D (.sat p v) = true ↔ CodeSat D p (v.map (Denote D)) := by simp [ModelBits]

theorem step_value (D : CountModel X) (p : FormulaCode) (v : List Ground) :
    RunBits (ModelBits D) (SemanticStep v p) = true ↔ CodeSat D p (v.map (Denote D)) := by
  have pt : Denote D .seed = D.point := rfl
  cases p with
  | ex p =>
    rw [witness_value]
    simp only [SemanticStep,RunBits,value_sat,List.map_cons,denote_call,Sum.elim_inr]
  | neg p => simp [SemanticStep,RunBits,ModelBits,CodeSat]
  | _ => simp [SemanticStep,RunBits,value_eq,value_rel,value_sat,map_lookup (Denote D),map_args (Denote D),pt,
      denote_call,CodeSat]

theorem model_ground {T : ℕ → Option FormulaCode} (D : CountModel X)
    (h : ∀ i p, T i = some p → CodeSat D p []) (u : InstanceCode) :
    RunBits (ModelBits D) (GroundTest T u) = true := by
  have eq := equations_correct _ _ (value_eq D)
  cases u with
  | input i =>
    simp only [GroundTest]
    cases ht : T i with
    | none => rfl
    | some p => exact (value_sat D p []).mpr (h i p ht)
  | refl x => exact (value_eq D x x).mpr rfl
  | flip x y =>
    rw [GroundTest,run_imp]
    exact fun e => (value_eq D y x).mpr ((value_eq D x y).mp e).symm
  | chain x y z =>
    rw [GroundTest,run_imp,RunBits,RunBits,Bool.and_eq_true]
    exact fun e => (value_eq D x z).mpr (((value_eq D x y).mp e.1).trans ((value_eq D y z).mp e.2))
  | func f l r =>
    rw [GroundTest,run_imp,eq]
    intro e
    exact (value_eq D _ _).mpr (by rw [denote_call,denote_call,e])
  | pred f l r =>
    rw [GroundTest,run_imp,eq,run_same,RunBits,RunBits,value_rel,value_rel]
    exact fun e => by rw [e]
  | step p v =>
    rw [GroundTest,run_same,RunBits,value_sat,step_value]
  | witness p v x =>
    rw [GroundTest,run_imp,RunBits,RunBits,value_sat,value_sat]
    exact fun a => ⟨_,a⟩

end SparseFO
