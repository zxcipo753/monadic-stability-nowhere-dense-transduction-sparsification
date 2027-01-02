module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Logic.Equiv.List
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
open Function Filter Finset Encodable
namespace SparseFO
variable {X : Type*} {Y : Type*} in
def Ladder (D : X → Y → Prop) (n : ℕ) : Prop :=
  ∃ a : Fin n → X, ∃ b : Fin n → Y, ∀ i j, D (a i) (b j) ↔ i ≤ j
section
variable {J : Type} {U : Type} {L : ℕ → Type} {B : Type} {T : Type} {N : Type} {X : Type} {Y : Type} {S : J → Type}
def Half (n : ℕ) : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → Prop
  | .inl i, .inr j => i ≤ j
  | .inr j, .inl i => i ≤ j
  | _, _ => False
abbrev StructureOn (L : ℕ → Type) (X : Type) := ∀ k, L k → (Fin k → X) → Prop
abbrev Structures (L : ℕ → Type) := ∀ X : Type, StructureOn L X → Prop
inductive RealFO (L : ℕ → Type) : Type → Type → Type 1 where
  | eq {P V} : V → V → RealFO L P V
  | atom {P V k} : L k → (Fin k → V) → RealFO L P V
  | mark {P V} : P → V → RealFO L P V
  | neg {P V} : RealFO L P V → RealFO L P V
  | conj {P V} : RealFO L P V → RealFO L P V → RealFO L P V
  | allOf {P V I : Type} [Finite I] : (I → RealFO L P V) → RealFO L P V
  | ex {P V I : Type} [Finite I] : RealFO L P (I ⊕ V) → RealFO L P V
  | subst {P V Q W} : (P → Q) → (V → W) → RealFO L P V → RealFO L Q W
structure Facts (U B N X : Type) where
  unary : U → X → Prop
  binary : B → X → X → Prop
  bit : N → Prop
inductive Sentence (U B N : Type) : ℕ → Type where
  | eq {n} : Fin n → Fin n → Sentence U B N n
  | unary {n} : U → Fin n → Sentence U B N n
  | binary {n} : B → Fin n → Fin n → Sentence U B N n
  | bit {n} : N → Sentence U B N n
  | neg {n} : Sentence U B N n → Sentence U B N n
  | conj {n} : Sentence U B N n → Sentence U B N n → Sentence U B N n
  | ex {n} : Sentence U B N (n+1) → Sentence U B N n
inductive Vertex (B X : Type) where
  | base : X → Vertex B X
  | left : B → X → Vertex B X
  | right : B → X → Vertex B X
  | marker : Vertex B X
  deriving Fintype
inductive Tag (U B N : Type) where
  | base
  | left : B → Tag U B N
  | right : B → Tag U B N
  | data : U → Tag U B N
  | marker
  | truth : N → Tag U B N
  deriving Fintype
inductive FormulaCode where
  | eq : ℕ → ℕ → FormulaCode
  | rel : ℕ → List ℕ → FormulaCode
  | bind : ℕ → List ℕ → FormulaCode → FormulaCode
  | neg : FormulaCode → FormulaCode
  | both : FormulaCode → FormulaCode → FormulaCode
  | ex : FormulaCode → FormulaCode
  deriving DecidableEq
abbrev FormData := ℕ × ℕ × ℕ × List ℕ
def FormNumber : FormulaCode → ℕ
  | .eq i j => encode ((0,i,j,[]) : FormData)
  | .rel i l => encode ((1,i,0,l) : FormData)
  | .bind i l p => encode ((2,i,FormNumber p,l) : FormData)
  | .neg p => encode ((3,FormNumber p,0,[]) : FormData)
  | .both p q => encode ((4,FormNumber p,FormNumber q,[]) : FormData)
  | .ex p => encode ((5,FormNumber p,0,[]) : FormData)
def FormDepth : FormulaCode → ℕ
  | .neg p | .ex p | .bind _ _ p => FormDepth p + 1
  | .both p q => max (FormDepth p) (FormDepth q) + 1
  | _ => 1
def FormRead : ℕ → ℕ → Option FormulaCode
  | 0,_ => none
  | d+1,n => match (decode n : Option FormData) with
    | some (0,i,j,_) => some (.eq i j)
    | some (1,i,_,l) => some (.rel i l)
    | some (2,i,j,l) => (FormRead d j).map (.bind i l)
    | some (3,i,_,_) => (FormRead d i).map .neg
    | some (4,i,j,_) => (FormRead d i).bind fun p => (FormRead d j).map (.both p)
    | some (5,i,_,_) => (FormRead d i).map .ex
    | _ => none
theorem read_formula (p : FormulaCode) (d : ℕ) (h : FormDepth p ≤ d) :
    FormRead d (FormNumber p) = some p := by
  induction p generalizing d with
  | eq | rel =>
    cases d with
    | zero => simp [FormDepth] at h
    | succ d => rw [FormNumber,FormRead,encodek]; rfl
  | both p q ih jh =>
    cases d with
    | zero => simp [FormDepth] at h
    | succ d =>
      simp only [FormDepth,Nat.succ_le_succ_iff,max_le_iff] at h
      rw [FormNumber,FormRead,encodek]
      simp [ih d h.1,jh d h.2]
  | bind _ _ p ih | neg p ih | ex p ih =>
    cases d with
    | zero => simp [FormDepth] at h
    | succ d =>
      simp only [FormDepth,Nat.succ_le_succ_iff] at h
      rw [FormNumber,FormRead,encodek]
      simp [ih d h]
instance : Encodable FormulaCode :=
  Encodable.ofLeftInjection (fun p => (FormDepth p,FormNumber p))
    (fun x => FormRead x.1 x.2) (fun p => read_formula p _ le_rfl)
abbrev PositiveSymbols (L : ℕ → Type) := Σ n, L (n+1)
structure GraphReader (L : ℕ → Type) (T : Type) where
  domain : Sentence T Unit Empty 1
  read : ∀ n, L n → Sentence T Unit Empty n
abbrev Slots (w : ℕ) := Fin (w+1)
abbrev Fits (L : ℕ → Type) (w : ℕ) := ∀ k, L (k+1) → k ≤ w
abbrev EntryData (t : ℕ) := Unit ⊕ (Fin t × Fin t × ℕ × ℕ) ⊕ (Fin t × ℕ × ℕ × ℕ)
abbrev WrittenData (L : ℕ → Type) (t u b : ℕ) :=
  Fin t × (Fin t → ℕ) × (Fin t → ℕ) × (Fin t → ℕ) × (Fin t → EntryData t) ×
  (Fin u → ℕ) × (Option (Fin b) → ℕ) × ℕ × (PositiveSymbols L → FormulaCode)
abbrev SchemeFrame := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev IndexPalette (S : J → Type) := J ⊕ (Σ j, S j)
def IndexName (S : J → Type) (j : J) (t : S j) : IndexPalette S := .inr ⟨j,t⟩
def AddBits (N : Type) : {n : ℕ} → Sentence U B Empty n → Sentence U B N n
  | _,.eq i j => .eq i j
  | _,.unary u i => .unary u i
  | _,.binary b i j => .binary b i j
  | _,.bit e => e.elim
  | _,.conj p q => .conj (AddBits N p) (AddBits N q)
  | _,.neg p => .neg (AddBits N p)
  | _,.ex p => .ex (AddBits N p)
def Within (E : X → X → Prop) (S : X → Prop) (x : X) : ℕ → X → Prop
  | 0, y => S x ∧ x = y
  | r+1, y => Within E S x r y ∨ (S y ∧ ∃ z, Within E S x r z ∧ E z y)
def CliqueMinor (E : X → X → Prop) (r n : ℕ) : Prop :=
  ∃ (S : Fin n → X → Prop) (c : Fin n → X),
    (∀ i, S i (c i)) ∧ (∀ i j x, S i x → S j x → i = j) ∧
    (∀ i x, S i x → Within E (S i) (c i) r x) ∧
    ∀ i j, i ≠ j → ∃ x y, S i x ∧ S j y ∧ E x y
def Simple (E : X → X → Prop) := (∀ x, ¬ E x x) ∧ (∀ x y, E x y → E y x)
def Sat (D : Facts U B N X) :
    {n : ℕ} → Sentence U B N n → (Fin n → X) → Prop
  | _,.eq i j,a => a i = a j
  | _,.unary u i,a => D.unary u (a i)
  | _,.binary b i j,a => D.binary b (a i) (a j)
  | _,.bit z,_ => D.bit z
  | _,.neg f,a => ¬ Sat D f a
  | _,.conj f g,a => Sat D f a ∧ Sat D g a
  | _,.ex f,a => ∃ x, Sat D f (Fin.cons x a)
def Edge (D : Facts U B N X) : Vertex B X → Vertex B X → Prop
  | .base x,.left _ y | .base x,.right _ y => x = y
  | .left _ y,.base x | .right _ y,.base x => x = y
  | .left b x,.right d y | .right d y,.left b x => b = d ∧ D.binary b x y
  | _,_ => False
def Mark (D : Facts U B N X) : Tag U B N → Vertex B X → Prop
  | .base,.base _ => True
  | .left b,.left d _ | .right b,.right d _ => b = d
  | .data u,.base x => D.unary u x
  | .marker,.marker => True
  | .truth z,.marker => D.bit z
  | _,_ => False
def GraphHost (D : Facts U B N X) : Facts (Tag U B N) Unit Empty (Vertex B X) :=
  ⟨Mark D,fun _ => Edge D,Empty.elim⟩
def CorrectGraph (G : Facts T Unit Empty Y) (R : GraphReader L T) (D : StructureOn L X)
    (f : X → Y) :=
  Injective f ∧ (∀ y, Sat G R.domain (fun _ => y) ↔ ∃ x, f x = y) ∧
  ∀ n r v, Sat G (R.read n r) (f ∘ v) ↔ D n r v
def FlagHost (i : J) (G : Facts (S i) Unit Empty Y) (marker : Y) :
    Facts (IndexPalette S) Unit Empty Y where
  unary
    | .inl j,y => i = j ∧ marker = y
    | .inr u,y => ∃ t, (⟨i,t⟩ : Σ j, S j) = u ∧ G.unary t y
  binary := G.binary
  bit := Empty.elim
end
section
variable {A : Type} {T : Type} {J : Type} {V : Type}
def QJoin : (J ⊕ V) × A → (J × A) ⊕ (V × A)
  | (.inl i,a) => .inl (i,a)
  | (.inr i,a) => .inr (i,a)
def Recolor (f : T → V) : {n : ℕ} → Sentence T Unit Empty n → Sentence V Unit Empty n
  | _,.eq i j => .eq i j
  | _,.unary u i => .unary (f u) i
  | _,.binary b i j => .binary b i j
  | _,.bit e => e.elim
  | _,.conj p q => .conj (Recolor f p) (Recolor f q)
  | _,.neg p => .neg (Recolor f p)
  | _,.ex p => .ex (Recolor f p)
end
section
variable {U : Type} {J : Type} {B : Type} {S : J → Type} {N : Type} {n : ℕ}
def Walk (b : B) (i j : Fin n) : Sentence (Tag U B N) Unit Empty n :=
  .ex (.ex (.conj (.unary (.left b) 1) (.conj (.unary (.right b) 0)
    (.conj (.binary () i.succ.succ 1)
      (.conj (.binary () 1 0) (.binary () 0 j.succ.succ))))))
def Compile : {n : ℕ} → Sentence U B N n → Sentence (Tag U B N) Unit Empty n
  | _,.eq i j => .eq i j
  | _,.unary u i => .unary (.data u) i
  | _,.binary b i j => Walk b i j
  | _,.bit z => .ex (.conj (.unary .marker 0) (.unary (.truth z) 0))
  | _,.neg f => .neg (Compile f)
  | _,.conj f g => .conj (Compile f) (Compile g)
  | _,.ex f => .ex (.conj (.unary .base 0) (Compile f))
def IndexCase (j : J) (p : Sentence (S j) Unit Empty n) :
    Sentence (IndexPalette S) Unit Empty n :=
  .conj (.ex (.unary (.inl j) 0)) (Recolor (IndexName S j) p)
end
section
open scoped Classical
section
variable {L : ℕ → Type} {X : Type} {I : Type}
def RealSat (D : StructureOn L X) : {P V : Type} → RealFO L P V →
    (P → Finset X) → (V → X) → Prop
  | _,_,.eq i j,_,a => a i = a j
  | _,_,.atom s v,_,a => D _ s (a ∘ v)
  | _,_,.mark p v,M,a => a v ∈ M p
  | _,_,.neg f,M,a => ¬ RealSat D f M a
  | _,_,.conj f g,M,a => RealSat D f M a ∧ RealSat D g M a
  | _,_,@RealFO.allOf _ _ _ _ _ f,M,a => ∀ i, RealSat D (f i) M a
  | _,_,@RealFO.ex _ _ _ _ _ f,M,a => ∃ x, RealSat D f M (Sum.elim x a)
  | _,_,.subst g h f,M,a => RealSat D f (M ∘ g) (a ∘ h)
abbrev TwoRoles := Unit ⊕ Unit
abbrev Different (n : ℕ) := {z : Fin n × Fin n // z.1 ≠ z.2}
abbrev OrderedLang (n : ℕ) := Bool × Fin n × Fin n
inductive EdgeOnly : ℕ → Type where
  | edge : EdgeOnly 2
def FromNumber (T : Type) [Encodable T] (n : ℕ) (d : T) : T := (decode n).getD d
abbrev Point (x : X) : Unit → X := fun _ => x
structure ForestOrder (O : X → X → Prop) : Prop where
  irrefl : ∀ x, ¬ O x x
  trans : ∀ {x y z}, O x y → O y z → O x z
  chain : ∀ {x y z}, O x z → O y z → O x y ∨ x = y ∨ O y x
def IsMatchingGraph (E : X → X → Prop) :=
  Simple E ∧ ∀ x y z, E x y → E x z → y = z
def OrderedData (E O : X → X → Prop) : StructureOn OrderedLang X :=
  fun _ t v => (if t.1 then O else E) (v t.2.1) (v t.2.2)
def StrictLine (O : X → X → Prop) :=
  (∀ x, ¬ O x x) ∧ (∀ x y z, O x y → O y z → O x z) ∧
  ∀ x y, x ≠ y → O x y ∨ O y x
def JointGraphTable (E O : X → X → Prop) (b : Bool) := if b then O else E
def SingleEdge (E : X → X → Prop) : StructureOn EdgeOnly X
  | _,.edge,v => E (v 0) (v 1)
abbrev BlockFO (L : ℕ → Type) (P : Type) (m n : ℕ) := RealFO L P (Fin m ⊕ Fin n)
abbrev LadderBook (L : ℕ → Type) := ∀ P : Type, [Finite P] → BlockFO L P 1 1 → ℕ
abbrev Bare (L : ℕ → Type) (I : Type) := RealFO L Empty I
def NowhereDense (K : ∀ X : Type, (X → X → Prop) → Prop) :=
  ∀ r, ∃ b, ∀ X E, K X E → ¬ CliqueMinor E r b
abbrev AtTwo {X : Type} (a b : X) : TwoRoles → X := Sum.elim (fun _ => a) (fun _ => b)
abbrev GraphOrderClass := ∀ X : Type, (X → X → Prop) → (X → X → Prop) → Prop
def OrderedClass (K : GraphOrderClass) : Structures OrderedLang := fun X D =>
  ∃ E O, K X E O ∧ D = OrderedData E O
structure OrderedScheme (L : ℕ → Type) (P : Type) (c : ℕ) where
  domain : Fin c → RealFO OrderedLang P Unit
  rel : ∀ n, L n → (Fin n → Fin c) → RealFO OrderedLang P (Fin n)
def ForgetOrder (K : GraphOrderClass) := fun X E => ∃ O, K X E O
abbrev LineLang (L : ℕ → Type) (n : ℕ) := L n ⊕ (Fin n × Fin n)
abbrev TreeFamily (L : ℕ → Type) :=
  ∀ X : Type, StructureOn L X → (X → X → Prop) → Prop
def AlwaysFO (L : ℕ → Type) (P V : Type) : RealFO L P V :=
  .allOf (I := Empty) Empty.elim
def DecodeRel (L : ℕ → Type) [Encodable (Σ n, L n)] (P V : Type) [Encodable V]
    (a b : ℕ) : RealFO L P V :=
  match (decode a : Option (Σ n, L n)) with
  | some ⟨k,r⟩ => match (decode b : Option (Fin k → V)) with
    | some f => .atom r f
    | none => AlwaysFO L P V
  | none => AlwaysFO L P V
def DecodeTest (L : ℕ → Type) [Encodable (Σ n, L n)] (P : Type) [Encodable P] :
    (V : Type) → [Encodable V] → FormulaCode → RealFO L P V
  | V,_,.eq i j => match (decode i : Option V),(decode j : Option V) with
    | some x,some y => .eq x y
    | _,_ => AlwaysFO L P V
  | V,_,.rel i l => DecodeRel L P V i (l.headD 0)
  | V,_,.bind 0 l _ => match (decode (l.headD 0) : Option (P × V)) with
    | some (a,b) => .mark a b
    | none => AlwaysFO L P V
  | V,_,.bind (k+1) _ t => .ex (I := Fin k) (DecodeTest L P (Fin k ⊕ V) t)
  | V,_,.ex _ => AlwaysFO L P V
  | V,_,.neg p => .neg (DecodeTest L P V p)
  | V,_,.both p q => .conj (DecodeTest L P V p) (DecodeTest L P V q)
def TestNumber (L : ℕ → Type) [Encodable (Σ n, L n)] (P V : Type) [Encodable P] [Encodable V]
    (n : ℕ) : RealFO L P V := DecodeTest L P V (FromNumber _ n (.eq 0 0))
def Interp {X : Type} (F : StructureOn L X) (p : Bare L I) (a : I → X) :=
  RealSat F p Empty.elim a
def PlainFamily (A : TreeFamily L) : Structures L := fun X D => ∃ O, A X D O
def LineData (D : StructureOn L X) (O : X → X → Prop) : StructureOn (LineLang L) X :=
  fun n r v => Sum.elim (fun j => D n j v) (fun ij => O (v ij.1) (v ij.2)) r
def JointFamily (A : TreeFamily L) : Structures (LineLang L) :=
  fun X D => ∃ B O, A X B O ∧ D = LineData B O
end
section
variable {L : ℕ → Type} {I : Type} {P : Type} {U : Type} {X : Type} {B : Type} {m : ℕ} {N : Type} {n : ℕ}
def Evaluate (D : StructureOn L X) (f : BlockFO L P m n) (M : P → Finset X)
    (a : Fin m → X) (b : Fin n → X) := RealSat D f M (Sum.elim a b)
def Conjoin (f : I → Sentence U B N n) : List I → Sentence U B N n
  | [] => .neg (.ex (.neg (.eq 0 0)))
  | i::l => .conj (f i) (Conjoin f l)
def Gamma (h : LadderBook L) : Structures L := fun X F =>
  Nonempty X ∧ ∀ P : Type, [Finite P] → ∀ (f : BlockFO L P 1 1) m,
    ¬ Ladder (Evaluate F f m) (h P f + 1)
end
section
variable {L : ℕ → Type} {X : Type} {Y : Type} {P : Type} {c : ℕ}
def OrderedOutput (T : OrderedScheme L P c) (E O : X → X → Prop)
    (D : StructureOn L Y) :=
  ∃ (m : P → Finset X) (e : Y → Fin c × X), Injective e ∧
    (∀ i x, RealSat (OrderedData E O) (T.domain i) m (Point x) ↔ ∃ y, e y = (i,x)) ∧
    ∀ n r v, RealSat (OrderedData E O) (T.rel n r (Prod.fst ∘ e ∘ v)) m
      (Prod.snd ∘ e ∘ v) ↔ D n r v
def ViaOrdered (K : GraphOrderClass) (H : Structures L) :=
  ∃ (c : ℕ) (_ : 0 < c) (P : Type) (_ : Finite P) (T : OrderedScheme L P c),
    ∀ Y D, H Y D → ∃ X E O, K X E O ∧ OrderedOutput T E O D
end
end
section
variable {L : ℕ → Type} {I : Type} {J : Type} {V : Type} {w : ℕ} {A : Type} {S : J → Type} {X : Type} {U : Type} {n : ℕ} {B : Type}
structure SortBook (L : ℕ → Type) (I A : Type) where
  real : I
  first : A
  domain : I → Bare L A
  kernel : I → Bare L (A ⊕ A)
abbrev RawTable (L : ℕ → Type) (I A V : Type) := (V → I) → Bare L (V × A)
inductive SortEntry {L : ℕ → Type} {I A : Type} (P : SortBook L I A)
    (level : I → ℕ) (i : I) : Type 1 where
  | origin : i = P.real → SortEntry P level i
  | pair (l r : I) (s : ℕ) (test : RawTable L I A (TwoRoles ⊕ Unit)) :
      level l < level i → level r < level i → 0 < s → SortEntry P level i
  | many (l : I) (k t : ℕ) (test : RawTable L I A (Fin k ⊕ Unit)) :
      level l < level i → 0 < t → 2*t ≤ k+1 → SortEntry P level i
structure Description (L : ℕ → Type) (I A U B : Type) where
  book : SortBook L I A
  level : I → ℕ
  step : ∀ i, SortEntry book level i
  colors : U → RawTable L I A Unit
  pairs : B → RawTable L I A TwoRoles
  bound : B → ℕ
  positive : ∀ b, 0 < bound b
  reader : ∀ n, L (n+1) → Sentence (I ⊕ U) B Empty (n+1)
variable (F : Description L I A U B)
def ProductBook (L : ℕ → Type) (w : ℕ) : SortBook L (Slots w) (Slots w) where
  real := 0
  first := 0
  domain i := .allOf fun j : {j : Slots w // i < j} => .eq j.val 0
  kernel _ := .allOf fun j => .eq (.inl j) (.inr j)
abbrev TripleSlot := TwoRoles ⊕ Unit
abbrev TLeft : TripleSlot := .inl (.inl ())
abbrev TRight : TripleSlot := .inl (.inr ())
abbrev TOut : TripleSlot := .inr ()
structure SchemeData (L : ℕ → Type) where
  tags : Type
  slots : Type
  marks : Type
  labels : Type
  [eqTags : DecidableEq tags]
  [nt : Finite tags]
  [ns : Finite slots]
  [nm : Finite marks]
  [nl : Finite labels]
  desc : Description L tags slots marks labels
attribute [instance] SchemeData.eqTags SchemeData.nt SchemeData.ns SchemeData.nm SchemeData.nl
def TextOf (U B : Type) [Encodable U] [Encodable B] :
    (n : ℕ) → FormulaCode → Sentence U B Empty (n+1)
  | _,.eq i j => .eq (FromNumber _ i 0) (FromNumber _ j 0)
  | n,.rel u _ => match (decode u : Option (U × Fin (n+1))) with
    | some (a,i) => .unary a i
    | none => .eq 0 0
  | n,.bind b _ _ => match (decode b : Option (B × Fin (n+1) × Fin (n+1))) with
    | some (a,i,j) => .binary a i j
    | none => .eq 0 0
  | n,.neg p => .neg (TextOf U B n p)
  | n,.both p q => .conj (TextOf U B n p) (TextOf U B n q)
  | n,.ex p => .ex (TextOf U B (n+1) p)
def QImp (p q : Bare L V) : Bare L V := .neg (.conj p (.neg q))
def QIff (p q : Bare L V) : Bare L V := .conj (QImp p q) (QImp q p)
def QEvery [Finite V] (p : Bare L V) : Bare L Empty :=
  .neg (.ex (I := V) (.neg (.subst id Sum.inl p)))
theorem q_imp (D : StructureOn L X) (p q : Bare L V) (v : V → X) :
    Interp D (QImp p q) v ↔ (Interp D p v → Interp D q v) := by
  change ¬ (_ ∧ ¬ _) ↔ _
  tauto
theorem q_iff (D : StructureOn L X) (p q : Bare L V) (v : V → X) :
    Interp D (QIff p q) v ↔ (Interp D p v ↔ Interp D q v) := by
  exact (and_congr (q_imp D p q v) (q_imp D q p v)).trans iff_iff_implies_and_implies.symm
def QConst (b : Prop) [Decidable b] : Bare L V :=
  let p := RealFO.allOf (L := L) (P := Empty) (V := V) (I := Empty) Empty.elim
  if b then p else .neg p
theorem q_const (b : Prop) [Decidable b] (D : StructureOn L X) (v : V → X) :
    Interp D (QConst b) v ↔ b := by
  by_cases e : b <;> simp [QConst,e,Interp,RealSat]
def TripleTags (i : Fin w) : TripleSlot → Slots w :=
  Sum.elim (AtTwo i.castSucc 0) (Point i.succ)
def BitTable (a : Fits L w) (s : PositiveSymbols L) :
    RawTable L (Slots w) (Slots w) Unit :=
  fun _ => .atom s.2 (fun i => ((),Fin.castLE (Nat.succ_le_succ (a _ s.2)) i))
def CasesReader (js : List J) (p : ∀ j, Sentence (S j) Unit Empty n) :
    Sentence (IndexPalette S) Unit Empty n :=
  .neg (Conjoin (fun j => .neg (IndexCase j (p j))) js)
def CombinedReader (js : List J) (R : ∀ j, GraphReader L (S j)) :
    GraphReader L (IndexPalette S) where
  domain := CasesReader js fun j => (R j).domain
  read n r := CasesReader js fun j => (R j).read n r
abbrev LocalPalette (_F : Description L I A U B) := Tag (I ⊕ U) B (L 0)
def LocalReader : GraphReader L (LocalPalette F) where
  domain := .unary (.data (.inl F.book.real)) 0
  read
    | 0,r => Compile (.bit r)
    | n+1,r => Compile (AddBits (L 0) (F.reader n r))
def AppendTable (L : ℕ → Type) (i : Fin w) : RawTable L (Slots w) (Slots w) TripleSlot :=
  fun t => .conj (.allOf fun j => QConst (t j = TripleTags i j))
    (.allOf fun j => .eq (TOut,j) (if j = i.succ then (TRight,0) else (TLeft,j)))
def ProductLevel (L : ℕ → Type) (w n : ℕ) :
    ∀ i, SortEntry (ProductBook L w) Fin.val i :=
  Fin.cases (.origin rfl) fun i =>
    .pair i.castSucc 0 (n+1) (AppendTable L i) (Nat.lt_succ_self _) (Nat.zero_lt_succ _)
      (Nat.zero_lt_succ _)
def FieldTable (L : ℕ → Type) (j : Slots w) : RawTable L (Slots w) (Slots w) TwoRoles :=
  fun t => .conj (QConst (t (.inr ()) = 0)) (.eq (.inl (),j) (.inr (),0))
abbrev Fallback (a : Fits L w) (n : ℕ) :
    Description L (Slots w) (Slots w) (PositiveSymbols L) (Slots w) where
  book := ProductBook L w
  level := Fin.val
  step := ProductLevel L w n
  colors := BitTable a
  pairs := FieldTable L
  bound _ := 2
  positive _ := by decide
  reader k r := .ex (.conj (.unary (.inr ⟨k,r⟩) 0)
    (Conjoin (fun i => .binary (Fin.castLE (Nat.succ_le_succ (a k r)) i) 0 i.succ)
      (List.finRange (k+1))))
abbrev SchemeColors (F : SchemeData L) := LocalPalette F.desc
def SharedReader (S : ℕ → SchemeData L) (k : ℕ) :
    GraphReader L (IndexPalette (fun i : Fin (k+1) => SchemeColors (S i))) :=
  CombinedReader (List.finRange (k+1)) fun i => LocalReader (S i).desc
end
variable {L : ℕ → Type} {I : Type} {A : Type} [DecidableEq I] (P : SortBook L I A) in
def QKernel (i : I) : Bare L (A ⊕ A) :=
  if i = P.real then .eq (.inl P.first) (.inr P.first) else P.kernel i
variable {L : ℕ → Type} (S : ℕ → SchemeData L) in
def WithEmpty : ℕ → SchemeData L
  | 0 => S 0
  | n+1 => S n
variable (L : ℕ → Type) in
def WrittenScheme {t w u b : ℕ}
    (F : Description L (Fin t) (Fin (w+1)) (Fin u) (Option (Fin b))) : SchemeData L :=
  {tags := Fin t, slots := Fin (w+1), marks := Fin u, labels := Option (Fin b), desc := F}
section
variable (L : ℕ → Type) [Encodable (Σ n, L n)] {t : ℕ}
def ReadBook (w : ℕ) (i : Fin t) (d r : Fin t → ℕ) : SortBook L (Fin t) (Fin (w+1)) :=
  ⟨i,0,fun j => TestNumber _ _ _ (d j),fun j => TestNumber _ _ _ (r j)⟩
def TableNumber (t w : ℕ) (V : Type) [Fintype V] [DecidableEq V] [Encodable V] (n : ℕ) :
    RawTable L (Fin t) (Fin (w+1)) V :=
  fun z => TestNumber _ _ _ (FromNumber ((V → Fin t) → ℕ) n (fun _ => 0) z)
end
variable {L : ℕ → Type} [Encodable (Σ n, L n)] {t : ℕ} {w : ℕ} (P : SortBook L (Fin t) (Fin (w+1))) (level : Fin t → ℕ) (i : Fin t) in
def ParseEntry : EntryData t → Option (SortEntry P level i)
  | .inl _ => if h : i = P.real then some (.origin h) else none
  | .inr (.inl (l,r,m,a)) =>
    if h : level l < level i ∧ level r < level i ∧ 0 < m then
      some (.pair l r m (TableNumber _ _ _ _ a) h.1 h.2.1 h.2.2) else none
  | .inr (.inr (l,k,m,a)) =>
    if h : level l < level i ∧ 0 < m ∧ 2*m ≤ k+1 then
      some (.many l k m (TableNumber _ _ _ _ a) h.1 h.2.1 h.2.2) else none
section
variable {L : ℕ → Type} {I : Type} {A : Type} {U : Type} {V : Type} {B : Type} {X : Type} [DecidableEq I] [Finite A] (F : Description L I A U B) (P : SortBook L I A)
def QDom (i : I) : Bare L A :=
  if i = P.real then .allOf (fun j => .eq j P.first) else P.domain i
def LiveCode (D : StructureOn L X) (i : I) (v : A → X) := Interp D (QDom P i) v
theorem real_code (D : StructureOn L X) (x : X) : LiveCode P D P.real (fun _ => x) := by
  unfold LiveCode QDom
  rw [ite_eq_left rfl]
  exact fun _ => rfl
def CodeRow (D : StructureOn L X) (i : I) (a b : A → X) :=
  LiveCode P D i b ∧ Interp D (QKernel P i) (Sum.elim a b)
def QFiber (D : StructureOn L X) (i : I) :=
  {r : (A → X) → Prop // ∃ a, LiveCode P D i a ∧ CodeRow P D i a = r}
abbrev QNode (D : StructureOn L X) := Σ i, QFiber P D i
def QMk (D : StructureOn L X) (i : I) (a : A → X) (h : LiveCode P D i a) : QNode P D :=
  ⟨i,CodeRow P D i a,a,h,rfl⟩
def PresentsNode (D : StructureOn L X) (i : I) (a : A → X) (x : QNode P D) :=
  ∃ h, QMk P D i a h = x
def QReal (D : StructureOn L X) (x : X) := QMk P D P.real (fun _ => x) (real_code P D x)
def QSame (i : I) (a b : A → V) : Bare L V :=
  .neg (.ex (I := A) (.neg (QIff
    (.conj (.subst id Sum.inl (QDom P i))
      (.subst id (Sum.elim (Sum.inr ∘ a) Sum.inl) (QKernel P i)))
    (.conj (.subst id Sum.inl (QDom P i))
      (.subst id (Sum.elim (Sum.inr ∘ b) Sum.inl) (QKernel P i))))))
theorem q_same (D : StructureOn L X) (i : I) (a b : A → V) (v : V → X) :
    Interp D (QSame P i a b) v ↔ CodeRow P D i (v ∘ a) = CodeRow P D i (v ∘ b) := by
  let t := fun c : A → V => RealFO.conj (.subst id Sum.inl (QDom P i))
    (.subst id (Sum.elim (Sum.inr ∘ c) Sum.inl) (QKernel P i))
  have eq (c : A → V) (w : A → X) :
      Interp D (t c) (Sum.elim w v) ↔ CodeRow P D i (v ∘ c) w := by
    apply and_congr Iff.rfl
    change Interp D (QKernel P i) (Sum.elim w v ∘ Sum.elim (Sum.inr ∘ c) Sum.inl) ↔ _
    rw [show Sum.elim w v ∘ Sum.elim (Sum.inr ∘ c) Sum.inl = Sum.elim (v ∘ c) w by
      funext j; cases j <;> rfl]
  change (¬ ∃ w, ¬ Interp D (QIff (t a) (t b)) (Sum.elim w v)) ↔ _
  simp only [not_exists,not_not,q_iff,eq,funext_iff,eq_iff_iff]
def KernelCheck [Finite I] : Bare L Empty :=
  .allOf fun i => QEvery (QImp
    (.conj (.subst id Sum.inl (QDom P i)) (.subst id Sum.inr (QDom P i)))
    (QIff (QKernel P i) (QSame P i Sum.inl Sum.inr)))
def LocalPoint (D : StructureOn L X) : X → Vertex B (QNode F.book D) :=
  Vertex.base ∘ QReal F.book D
def Shows (P : SortBook L I A) (D : StructureOn L X) (t : V → I)
    (w : V × A → X) (v : V → QNode P D) :=
  ∀ j, PresentsNode P D (t j) (fun a => w (j,a)) (v j)
def LegalVec (P : SortBook L I A) (D : StructureOn L X) (t : V → I)
    (w : V × A → X) := ∀ j, LiveCode P D (t j) (fun a => w (j,a))
def QLegal (P : SortBook L I A) [Finite V] (t : V → I) : Bare L (V × A) :=
  .allOf fun j => .subst id (Prod.mk j) (QDom P (t j))
structure QExpr (P : SortBook L I A) (V : Type) where
  code : RawTable L I A V
  run : ∀ {X : Type} (D : StructureOn L X), (V → QNode P D) → Prop
  sound : ∀ {X : Type} (D : StructureOn L X) t w v, Shows P D t w v →
    (Interp D (code t) w ↔ run D v)
end
variable {L : ℕ → Type} {I : Type} {A : Type} {X : Type} {D : StructureOn L X} [DecidableEq I] [Finite A] (P : SortBook L I A) in
theorem code_onto (x : QNode P D) : ∃ a, PresentsNode P D x.1 a x := by
  rcases x with ⟨i,r,a,h,rfl⟩
  exact ⟨a,h,rfl⟩
section
variable {L : ℕ → Type} {I : Type} {A : Type} {J : Type} {V : Type} {W : Type} {X : Type} [DecidableEq I] [Finite A] {P : SortBook L I A} {D : StructureOn L X}
theorem shows_onto (v : V → QNode P D) : ∃ t w, Shows P D t w v := by
  choose w h using fun j => code_onto P (v j)
  exact ⟨fun j => (v j).1,fun z => w z.1 z.2,h⟩
theorem shows_live {t : V → I} {w : V × A → X} {v : V → QNode P D}
    (h : Shows P D t w v) : LegalVec P D t w :=
  fun j => (h j).choose
theorem live_shows {t : V → I} {w : V × A → X} (h : LegalVec P D t w) :
    ∃ v, Shows P D t w v :=
  ⟨fun j => QMk P D (t j) (fun a => w (j,a)) (h j),fun _ => ⟨_,rfl⟩⟩
theorem shows_tags {t : V → I} {w : V × A → X} {v : V → QNode P D}
    (h : Shows P D t w v) : t = fun j => (v j).1 := by
  funext i
  exact congrArg Sigma.fst (h i).choose_spec
theorem shows_change {t : V → I} {a b : V × A → X} {v : V → QNode P D}
    (h : Shows P D t a v) :
    Shows P D t b v ↔ LegalVec P D t b ∧
      ∀ j, CodeRow P D (t j) (a ∘ Prod.mk j) = CodeRow P D (t j) (b ∘ Prod.mk j) := by
  constructor
  · intro g
    exact ⟨shows_live g, fun j => congrArg (fun z : QNode P D => z.2.val)
      ((h j).choose_spec.trans (g j).choose_spec.symm)⟩
  rintro ⟨live,e⟩ j
  exact ⟨live j,(congrArg (Sigma.mk (t j)) (Subtype.ext (e j).symm)).trans (h j).choose_spec⟩
def QRename (p : QExpr P V) (f : V → W) : QExpr P W where
  code t := .subst id (Prod.map f id) (p.code (t ∘ f))
  run D v := p.run D (v ∘ f)
  sound D t w v h := p.sound D (t ∘ f) (w ∘ Prod.map f id) (v ∘ f) (fun i => h (f i))
def QNot (p : QExpr P V) : QExpr P V where
  code t := .neg (p.code t)
  run D v := ¬ p.run D v
  sound D t w v h := not_congr (p.sound D t w v h)
def QAnd (p q : QExpr P V) : QExpr P V where
  code t := .conj (p.code t) (q.code t)
  run D v := p.run D v ∧ q.run D v
  sound D t w v h := and_congr (p.sound D t w v h) (q.sound D t w v h)
def QIf (p q : QExpr P V) : QExpr P V where
  code t := QImp (p.code t) (q.code t)
  run D v := p.run D v → q.run D v
  sound D t w v h := (q_imp D _ _ w).trans (imp_congr (p.sound D t w v h) (q.sound D t w v h))
def QAll [Finite J] (f : J → QExpr P V) : QExpr P V where
  code t := .allOf (fun i => (f i).code t)
  run D v := ∀ i, (f i).run D v
  sound D t w v h := forall_congr' fun i => (f i).sound D t w v h
def QTag (j : V) (i : I) : QExpr P V where
  code t := QConst (t j = i)
  run D v := (v j).1 = i
  sound D t w v h := by
    rw [q_const]
    obtain ⟨_,e⟩ := h j
    rw [← e]
    rfl
def QEqual (j k : V) : QExpr P V where
  code t := .conj (QConst (t j = t k)) (QSame P (t j) (Prod.mk j) (Prod.mk k))
  run D v := v j = v k
  sound D t w v h := by
    apply (and_congr (q_const _ D w) (q_same P D _ _ _ w)).trans
    obtain ⟨hj,ej⟩ := h j
    obtain ⟨hk,ek⟩ := h k
    rw [← ej,← ek]
    constructor
    · generalize t j = a at *
      generalize t k = b at *
      rintro ⟨rfl,e⟩
      exact congrArg (Sigma.mk _) (Subtype.ext e)
    intro e
    exact ⟨congrArg Sigma.fst e,by
      have eq := congrArg (fun z : QNode P D => z.2.val) e
      change CodeRow P D (t j) _ = CodeRow P D (t k) _ at eq
      rw [← show t j = t k from congrArg Sigma.fst e] at eq
      exact eq⟩
def QBinary (p : QExpr P TwoRoles) (D : StructureOn L X) (x y : QNode P D) :=
  p.run D (AtTwo x y)
def QDistinct {n : ℕ} (f : Fin n → J) : QExpr P J :=
  QAll fun d : Different n => QNot (QEqual (f d.val.1) (f d.val.2))
end
section
variable {L : ℕ → Type} {I : Type} {A : Type} {J : Type} {V : Type} {K : Type} [DecidableEq I] [Finite A] {P : SortBook L I A} {k : ℕ} [Finite I]
def QSome [Finite J] (p : QExpr P (J ⊕ V)) : QExpr P V where
  code t := .neg (.allOf fun s : J → I => .neg (.ex (I := J × A)
    (.conj (.subst id Sum.inl (QLegal P s)) (.subst id QJoin (p.code (Sum.elim s t))))))
  run D v := ∃ u, p.run D (Sum.elim u v)
  sound := by
    intro X D t w v h
    have e (s : J → I) (a : J × A → X) (u : J → QNode P D) (hu : Shows P D s a u) :
        Interp D (p.code (Sum.elim s t)) (Sum.elim a w ∘ QJoin) ↔ p.run D (Sum.elim u v) :=
      p.sound _ _ _ _ (by rintro (i|i); exact hu i; exact h i)
    change (¬ ∀ s, ¬ ∃ a, LegalVec P D s a ∧
      Interp D (p.code (Sum.elim s t)) (Sum.elim a w ∘ QJoin)) ↔ _
    simp only [not_forall,not_not]
    constructor
    · rintro ⟨s,a,ok,g⟩
      obtain ⟨u,hu⟩ := live_shows ok
      exact ⟨u,(e s a u hu).mp g⟩
    rintro ⟨u,g⟩
    obtain ⟨s,a,hu⟩ := shows_onto u
    exact ⟨s,a,shows_live hu,(e s a u hu).mpr g⟩
def QFor [Finite J] (p : QExpr P J) : Bare L Empty :=
  .allOf fun s => QEvery (QImp (QLegal P s) (p.code s))
def QBan (p : QExpr P TwoRoles) (s : ℕ) : Bare L Empty :=
  QFor (QIf (QAnd (QDistinct (n := s) Sum.inl) (QDistinct (n := s) Sum.inr))
    (QNot (QAll fun i => QAll fun j => QRename p (AtTwo (.inl i) (.inr j)))))
def QSupply [Finite J] (p : QExpr P (J ⊕ Unit)) (i : I) (src : J → I) : Bare L Empty :=
  QFor (QIf (QTag () i) (QSome (QAnd (QAll fun j => QTag (.inl j) (src j)) p)))
def QDetermines [Finite V] [Finite K] (p : QExpr P V) (f : K → V) (j : V) : Bare L Empty :=
  QFor (QIf (QAnd (QRename p Sum.inl) (QRename p Sum.inr))
    (QIf (QAll fun k => QEqual (.inl (f k)) (.inr (f k))) (QEqual (.inl j) (.inr j))))
def QPairDomain (p : QExpr P (TwoRoles ⊕ Unit)) : QExpr P TwoRoles :=
  QSome (QRename p Sum.swap)
def PairTests (p : QExpr P (TwoRoles ⊕ Unit)) (i l r : I) (s : ℕ) : Bare L Empty :=
  .conj (QSupply p i (AtTwo l r)) (.conj (QDetermines p Sum.inl (.inr ()))
    (.conj (.allOf fun j => QDetermines p Sum.inr (.inl j)) (QBan (QPairDomain p) s)))
def QRecover (p : QExpr P (Fin k ⊕ Unit)) (t : ℕ) : Bare L Empty :=
  .allOf fun s : {s : Finset (Fin k) // s.card = t} =>
    QDetermines p (fun j : ↥s.val => .inl j.val) (.inr ())
def ListTests (p : QExpr P (Fin k ⊕ Unit)) (i l : I) (t : ℕ) : Bare L Empty :=
  .conj (QSupply p i (fun _ => l)) (QRecover p t)
end
variable {L : ℕ → Type} {X : Type} in
abbrev SchemeVertex (F : SchemeData L) (D : StructureOn L X) :=
  Vertex F.labels (QNode F.desc.book D)
variable {L : ℕ → Type} {I : Type} {A : Type} {V : Type} [DecidableEq I] [Finite A] [Finite V] in
def QLift (P : SortBook L I A) (f : RawTable L I A V) : QExpr P V where
  code t := .ex (I := V × A) (.conj (.subst id Sum.inl (QLegal P t))
    (.conj (.allOf fun j => QSame P (t j) (Sum.inr ∘ Prod.mk j) (Sum.inl ∘ Prod.mk j))
      (.subst id Sum.inl (f t))))
  run D v := ∃ t w, Shows P D t w v ∧ Interp D (f t) w
  sound := by
    intro X D t w v h
    have e (b : V × A → X) :
        (LegalVec P D t b ∧ ((∀ j, Interp D (QSame P (t j)
          (Sum.inr ∘ Prod.mk j) (Sum.inl ∘ Prod.mk j)) (Sum.elim b w)) ∧
          Interp D (f t) b)) ↔ Shows P D t b v ∧ Interp D (f t) b := by
      simp only [q_same,shows_change h,and_assoc]
      rfl
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨t,b,(e b).mp hb⟩
    rintro ⟨s,b,g,k⟩
    have eq := (shows_tags g).trans (shows_tags h).symm
    subst s
    exact ⟨b,(e b).mpr ⟨g,k⟩⟩
section
variable {L : ℕ → Type} {I : Type} {A : Type} {U : Type} {B : Type} {X : Type} [DecidableEq I] [Finite A] (F : Description L I A U B)
def UnaryExpr : I ⊕ U → QExpr F.book Unit
  | .inl i => QTag () i
  | .inr u => QLift F.book (F.colors u)
def PairExpr (b : B) : QExpr F.book TwoRoles := QLift F.book (F.pairs b)
def QFacts (D : StructureOn L X) : Facts (I ⊕ U) B Empty (QNode F.book D) :=
  ⟨fun u x => (UnaryExpr F u).run D (Point x),fun b => QBinary (PairExpr F b) D,Empty.elim⟩
def LocalFacts (D : StructureOn L X) : Facts (I ⊕ U) B (L 0) (QNode F.book D) :=
  ⟨(QFacts F D).unary,(QFacts F D).binary,fun r => D 0 r Fin.elim0⟩
abbrev BuiltHost (D : StructureOn L X) := GraphHost (LocalFacts F D)
end
variable {L : ℕ → Type} {I : Type} {A : Type} {V : Type} [DecidableEq I] [Finite A] [Finite V] [Finite I] in
def InvarianceCheck (P : SortBook L I A) (f : RawTable L I A V) : Bare L Empty :=
  .allOf fun t => QEvery (QImp (QLegal P t) (QIff (f t) ((QLift P f).code t)))
section
variable {L : ℕ → Type} {I : Type} {A : Type} {J : Type} {U : Type} {B : Type} [DecidableEq I] [Finite A] {P : SortBook L I A} {i : I} {level : I → ℕ} [Finite I] (F : Description L I A U B)
def TypedTable [Finite J] (P : SortBook L I A) (p : RawTable L I A J) (t : J → I) :
    Bare L Empty :=
  .conj (InvarianceCheck P p) (QFor (QIf (QLift P p) (QAll fun j => QTag j (t j))))
def StoredCheck [Finite U] [Finite B] : Bare L Empty :=
  .conj (.allOf fun u => InvarianceCheck F.book (F.colors u))
    (.allOf fun b => .conj (InvarianceCheck F.book (F.pairs b))
      (QBan (PairExpr F b) (F.bound b)))
def QRead : {n : ℕ} → Sentence (I ⊕ U) B Empty n → QExpr F.book (Fin n)
  | _,.eq i j => QEqual i j
  | _,.unary u i => QRename (UnaryExpr F u) (Point i)
  | _,.binary b i j => QRename (PairExpr F b) (AtTwo i j)
  | _,.bit z => z.elim
  | _,.neg p => QNot (QRead p)
  | _,.conj p q => QAnd (QRead p) (QRead q)
  | _,.ex p => QSome (J := Unit) (QRename (QRead p) (Fin.cases (.inl ()) Sum.inr))
def RealTest {n : ℕ} (p : Sentence (I ⊕ U) B Empty n) : Bare L (Fin n) :=
  .subst id Prod.fst ((QRead F p).code (fun _ => F.book.real))
def ReaderCheck [Finite (PositiveSymbols L)] : Bare L Empty :=
  .allOf fun u : PositiveSymbols L =>
    QEvery (QIff (RealTest F (F.reader u.1 u.2)) (.atom u.2 id))
def EntryCheck : SortEntry P level i → Bare L Empty
  | .origin _ => QConst True
  | .pair l r s p _ _ _ => .conj (TypedTable P p (Sum.elim (AtTwo l r) (Point i)))
      (PairTests (QLift P p) i l r s)
  | .many l _ t p _ _ _ => .conj (TypedTable P p (Sum.elim (fun _ => l) (Point i)))
      (ListTests (QLift P p) i l t)
def SortCheck : Bare L Empty :=
  .conj (KernelCheck F.book) (.allOf fun i => EntryCheck (F.step i))
end
variable {L : ℕ → Type} {I : Type} {A : Type} {U : Type} {B : Type} [DecidableEq I] [Finite A] [Finite I] (F : Description L I A U B) [Finite U] [Finite B] [Finite (PositiveSymbols L)] in
def LocalOK : Bare L Empty :=
  .conj (SortCheck F) (.conj (StoredCheck F) (ReaderCheck F))
section
variable {L : ℕ → Type} {X : Type} {w : ℕ} [Finite (PositiveSymbols L)]
def PassesAt (S : ℕ → SchemeData L) (D : StructureOn L X) (j : ℕ) :=
  Interp D (LocalOK (S j).desc) Empty.elim
def FirstPass (S : ℕ → SchemeData L) (D : StructureOn L X) (j : ℕ) :=
  PassesAt S D j ∧ ∀ i, PassesAt S D i → j ≤ i
def ProductScheme (a : Fits L w) (n : ℕ) : SchemeData L where
  tags := Slots w
  slots := Slots w
  marks := PositiveSymbols L
  labels := Slots w
  desc := Fallback a n
end
variable {L : ℕ → Type} {X : Type} {k : ℕ} in
def IndexedHost (S : ℕ → SchemeData L) (D : StructureOn L X) (i : Fin (k+1)) :
    Facts (IndexPalette (fun j : Fin (k+1) => SchemeColors (S j))) Unit Empty
      (SchemeVertex (S i) D) :=
  FlagHost (S := fun j : Fin (k+1) => SchemeColors (S j)) i
    (BuiltHost (S i).desc D) Vertex.marker
section
variable (L : ℕ → Type) [Encodable (Σ n, L n)]
def GatherSteps {t w : ℕ} (P : SortBook L (Fin t) (Fin (w+1))) (l : Fin t → ℕ)
    (z : Fin t → EntryData t) : Option (∀ i, SortEntry P l i) :=
  if h : ∀ i, (ParseEntry P l i (z i)).isSome then
    some (fun i => (ParseEntry P l i (z i)).get (h i)) else none
def DecodeWritten (w : ℕ) {t u b : ℕ} (z : WrittenData L t u b) : Option (SchemeData L) :=
  let (i,d,r,l,e,g,h,m,p) := z
  let P := ReadBook L w i d r
  (GatherSteps L P l e).map fun step =>
    WrittenScheme L (u := u) (b := b)
      ⟨P,l,step,fun i => TableNumber L t w Unit (g i),
        fun i => TableNumber L t w TwoRoles (h i),fun _ => m+1,fun _ => Nat.succ_pos _,
        fun n a => TextOf _ _ n (p ⟨n,a⟩)⟩
end
variable (L : ℕ → Type) [Encodable (Σ n, L n)] [Encodable (PositiveSymbols L)] [Fintype (PositiveSymbols L)] in
def ParseScheme (x : ℕ) : Option (SchemeData L) :=
  match (decode x : Option SchemeFrame) with
  | none => none
  | some (t,w,u,b,z) => match (decode z : Option (WrittenData L t u b)) with
    | none => none
    | some a => DecodeWritten L w a
variable {L : ℕ → Type} [Encodable (Σ n, L n)] [Encodable (PositiveSymbols L)] [Fintype (PositiveSymbols L)] in
def UniversalSchedule {w : ℕ} (a : Fits L w) (z : ℕ) : SchemeData L :=
  match (decode z : Option (ℕ ⊕ ℕ)) with
  | some (.inl n) => ProductScheme a n
  | some (.inr n) => (ParseScheme L n).getD (ProductScheme a 0)
  | none => ProductScheme a 0
noncomputable section
section
open scoped Classical
section
variable {η : ℝ} {J : ℕ → Type} {P : Type} {X : Type} {L : ℕ → Type} {B : Type} {c : ℕ}
def IncCount (E : X → X → Prop) (s u : Finset X) :=
  ∑ x ∈ s, (u.filter (E x)).card
structure GraphScheme (L : ℕ → Type) (P : Type) (c : ℕ) where
  dom : Fin c → RealFO L P Unit
  edge : Fin c → Fin c → RealFO L P Bool
structure CopyScheme (L J : ℕ → Type) (P : Type) (c : ℕ) where
  domain : Fin c → RealFO L P Unit
  rel : ∀ n, J n → (Fin n → Fin c) → RealFO L P (Fin n)
structure ChainSum where
  base : Type
  [finite : Finite base]
  edge : base → base → Prop
  order : base → base → Prop
  len : base → ℕ
attribute [instance] ChainSum.finite
variable (S : ChainSum)
abbrev BlockPoint (S : ChainSum) := Σ x, Fin (S.len x + 1)
inductive PrivateLang : ℕ → Type where
  | center : PrivateLang 1
  | edge : PrivateLang 2
  | owner : PrivateLang 2
  | lt : PrivateLang 2
abbrev TwoSides := Fin 2
def ParallelChains (w h : ℕ) (x y : Fin w × Fin h) := x.1 = y.1 ∧ x.2 < y.2
def EdgeNumber (E : X → X → Prop) (s : Finset X) := IncCount E s s / 2
def EndPair (x y : X) (b : Bool) := if b then y else x
def FlatCell (F : B → X → X → Prop) (π : X → X) (a b : X) :=
  ∀ j x y z w, π x = a → π y = b → π z = a → π w = b → (F j x y ↔ F j z w)
structure RedMap (F : B → X → X → Prop) (d : ℕ) (π : X → X) where
  near : X → Finset X
  self : ∀ a, a ∈ near a
  degree : ∀ a, (near a).card ≤ d+1
  flat : ∀ a b, b ∉ near a → FlatCell F π a b ∧ FlatCell F π b a
def Fuse (a b : X) (π : X → X) (x : X) := if π x = a then b else π x
inductive Contracts (F : B → X → X → Prop) (d : ℕ) : (X → X) → Prop where
  | last {π : X → X} (one : ∀ x y, π x = π y) : Contracts F d π
  | merge {π : X → X} (r : RedMap F d π) (a b : X) (ne : a ≠ b)
      (live : a ∈ Set.range π) (other : b ∈ Set.range π)
      (tail : Contracts F d (Fuse a b π)) : Contracts F d π
def TwinWidthLE (F : B → X → X → Prop) (d : ℕ) := Contracts F d id
def MaxDegree (E : X → X → Prop) (k : ℕ) :=
  ∀ x, ∃ s : Finset X, s.card ≤ k ∧ ∀ y, E x y → y ∈ s
theorem almost_linear_edges {K : ∀ X : Type, (X → X → Prop) → Prop}
    (nd : NowhereDense K) (positive : 0 < η) :
    ∃ N : ℕ, ∀ (X : Type) (E : X → X → Prop) (s : Finset X),
      K X E → Simple E → N ≤ s.card → (EdgeNumber E s : ℝ) < (s.card : ℝ)^(1+η) := by sorry
abbrev OrderFamily := ∀ X : Type, (X → X → Prop) → Prop
abbrev BaseFamily := ∀ X : Type, (X → X → Prop) → Prop
def EmbedOrder {X Y : Type} (O : X → X → Prop) (R : Y → Y → Prop) :=
  ∃ f : X → Y, Injective f ∧ ∀ i j, O i j ↔ R (f i) (f j)
def HereditaryOrder (T : OrderFamily) := ∀ X Y O R, T Y R → @EmbedOrder X Y O R → T X O
def Tall (T : OrderFamily) :=
  ∀ n, ∃ X O, T X O ∧ EmbedOrder (fun i j : Fin n => i < j) O
def AllParallel (T : OrderFamily) := ∀ w h, T _ (ParallelChains w h)
def SupportsBase (G : BaseFamily) (K : GraphOrderClass) :=
  ∀ (X : Type) [Finite X] (E : X → X → Prop), G X E → Simple E → ∃ O, K X E O
def DegreeGraphs (k : ℕ) : BaseFamily := fun X E => Finite X ∧ Simple E ∧ MaxDegree E k
def HasVertex (G : BaseFamily) :=
  ∃ (X : Type) (_ : Finite X) (_ : Nonempty X) (E : X → X → Prop), G X E ∧ Simple E
def LinearMatchingCover (H : Structures J) :=
  ∃ (K : GraphOrderClass) (d : ℕ), ViaOrdered K H ∧ ∀ X E O, K X E O →
    Finite X ∧ StrictLine O ∧ IsMatchingGraph E ∧ TwinWidthLE (JointGraphTable E O) d
def BlockGraph (i j : BlockPoint S) := i.2 = 0 ∧ j.2 = 0 ∧ S.edge i.1 j.1
def IsCenter (y : BlockPoint S) := y.2 = 0
def Owns (x y : BlockPoint S) := IsCenter S x ∧ ¬ IsCenter S y ∧ x.1 = y.1
def FiberLT (x y : BlockPoint S) :=
  ¬ IsCenter S x ∧ ¬ IsCenter S y ∧ x.1 = y.1 ∧ x.2.val < y.2.val
def PrivateData : StructureOn PrivateLang (BlockPoint S)
  | _,.center,v => IsCenter S (v 0)
  | _,.edge,v => BlockGraph S (v 0) (v 1)
  | _,.owner,v => Owns S (v 0) (v 1)
  | _,.lt,v => FiberLT S (v 0) (v 1)
def SideValid (a : TwoSides) (x : BlockPoint S) := a = 0 ∨ ¬ IsCenter S x
def SideArc (a b : TwoSides) (x y : BlockPoint S) :=
  a = 0 ∧ b = 1 ∧ ¬ IsCenter S x ∧ (x = y ∨ FiberLT S x y)
abbrev SidePoint := {z : TwoSides × BlockPoint S // SideValid S z.1 z.2}
def ChosenDomain (T : GraphScheme L P c) (D : StructureOn L X) (M : P → Finset X)
    (x : Fin c × X) := RealSat D (T.dom x.1) M (fun _ => x.2)
def PrivateEdge (x y : SidePoint S) :=
  BlockGraph S x.val.2 y.val.2 ∨ Owns S x.val.2 y.val.2 ∨ Owns S y.val.2 x.val.2 ∨
    SideArc S x.val.1 y.val.1 x.val.2 y.val.2 ∨ SideArc S y.val.1 x.val.1 y.val.2 x.val.2
def PrivateRelations (G : BaseFamily) : Structures PrivateLang := fun X D =>
  ∃ S : ChainSum, G S.base S.edge ∧ Simple S.edge ∧ (∀ x, 0 < S.len x) ∧
    (⟨X,D⟩ : Σ Y, StructureOn PrivateLang Y) = ⟨BlockPoint S,PrivateData S⟩
def PrivateGraphs (G : BaseFamily) : Structures EdgeOnly := fun X D =>
  ∃ S : ChainSum, G S.base S.edge ∧ Simple S.edge ∧ (∀ x, 0 < S.len x) ∧
    (⟨X,D⟩ : Σ Y, StructureOn EdgeOnly Y) = ⟨SidePoint S,SingleEdge (PrivateEdge S)⟩
end
variable {X : Type} {P : Type} {L : ℕ → Type} in
def ReadEdge (D : StructureOn L X) (f : RealFO L P Bool) (M : P → Finset X) (x y : X) :=
  RealSat D f M (EndPair x y)
section
variable {L : ℕ → Type} {J : ℕ → Type} {P : Type} {X : Type} {Y : Type} {c : ℕ} (T : CopyScheme L J P c)
structure ReadsCopy (D : StructureOn L X) (M : P → Finset X)
    (e : Y → Fin c × X) (E : StructureOn J Y) : Prop where
  inj : Injective e
  dom : ∀ i x, RealSat D (T.domain i) M (Point x) ↔ ∃ y, e y = (i,x)
  atom : ∀ n j v, RealSat D (T.rel n j (Prod.fst ∘ e ∘ v)) M (Prod.snd ∘ e ∘ v) ↔ E n j v
def ContainsCopy (A : Structures L) (H : Structures J) :=
  ∀ Y E, H Y E → ∃ X D, A X D ∧ ∃ M e, ReadsCopy T D M e E
end
section
variable {P : Type} {G : BaseFamily} {X : Type} {L : ℕ → Type} {n : ℕ} {c : ℕ}
def ChosenGraph (T : GraphScheme L P c) (D : StructureOn L X) (M : P → Finset X)
    (x y : Fin c × X) := x ≠ y ∧ ReadEdge D (T.edge x.1 y.1) M x.2 y.2 ∧
      ReadEdge D (T.edge y.1 x.1) M y.2 x.2
def TransducesGraph (K : Structures L) (T : GraphScheme L P c) (G : Fin n → Fin n → Prop) :=
  ∃ (X : Type) (_ : Finite X) (D : StructureOn L X), K X D ∧ ∃ (M : P → Finset X)
    (e : Fin n ≃ {x // ChosenDomain T D M x}),
      ∀ i j, ChosenGraph T D M (e i).val (e j).val ↔ G i j
def MonadicallyDependent (K : Structures L) :=
  ∀ c : ℕ, 0 < c → ∀ P : Type, [Finite P] → ∀ T : GraphScheme L P c,
    ∃ n, ∃ G : Fin n → Fin n → Prop, Simple G ∧ ¬ TransducesGraph K T G
structure OrderedHosts (K : GraphOrderClass) : Prop where
  finite : ∀ X E O, K X E O → Finite X
  simple : ∀ X E O, K X E O → Simple E
  order : ∀ X E O, K X E O → ForestOrder O
  joint : MonadicallyDependent (OrderedClass K)
def OrderedBase (G : BaseFamily) :=
  ∃ K : GraphOrderClass, OrderedHosts K ∧ SupportsBase G K ∧
    ∀ X E O, K X E O → G X E ∧ StrictLine O
def SparseOrderCover (H : Structures L) :=
  ∃ K, OrderedHosts K ∧ NowhereDense (ForgetOrder K) ∧ ViaOrdered K H
def MatchingOrderCover (H : Structures L) :=
  ∃ K, OrderedHosts K ∧ (∀ X E O, K X E O → IsMatchingGraph E) ∧ ViaOrdered K H
def JointLines (K : Structures L) :=
  ∃ H : Structures (LineLang L), MonadicallyDependent H ∧
    ∀ X D, K X D → ∃ O, StrictLine O ∧ H X (LineData D O)
def TreeCover {L : ℕ → Type} (T : OrderFamily) (H : Structures L) :=
  ∃ K, OrderedHosts K ∧ NowhereDense (ForgetOrder K) ∧ (∀ X E O, K X E O → T X O) ∧ ViaOrdered K H
/-- Both representations of private finite orders, with one and the same
criterion for all hereditary families of forest orders. -/
theorem private_orders (nd : NowhereDense G) (present : HasVertex G) :
    (MonadicallyDependent (PrivateRelations G) ∧ MonadicallyDependent (PrivateGraphs G)) ∧
    ∀ T, HereditaryOrder T →
      ((TreeCover T (PrivateRelations G) ↔ Tall T ∧ (AllParallel T ∨ OrderedBase G)) ∧
       (TreeCover T (PrivateGraphs G) ↔ Tall T ∧ (AllParallel T ∨ OrderedBase G))) ∧
      ((TreeCover T (PrivateRelations (DegreeGraphs 3)) ↔ AllParallel T) ∧
       (TreeCover T (PrivateGraphs (DegreeGraphs 3)) ↔ AllParallel T) ∧
       (TreeCover T (PrivateRelations (DegreeGraphs 2)) ↔ Tall T) ∧
       (TreeCover T (PrivateGraphs (DegreeGraphs 2)) ↔ Tall T)) := by sorry
end
section
variable {J : ℕ → Type} {L : ℕ → Type} {X : Type} {P : Type} {c : ℕ}
def PairTable (D : StructureOn L X) (j : L 2) (x y : X) :=
  D 2 j (Fin.cases x (fun _ => y))
def BoundedTwinWidth (K : Structures L) :=
  ∃ d, ∀ X D, K X D → TwinWidthLE (PairTable D) d
def LinearCover (H : Structures J) :=
  ∃ (L : ℕ → Type) (_ : Finite (Σ n, L n)) (K : Structures (LineLang L)),
    MonadicallyDependent K ∧ (∀ X D, K X D → Finite X ∧
      ∃ A O, StrictLine O ∧ D = LineData A O) ∧
    ∃ (c : ℕ) (_ : 0 < c) (P : Type) (_ : Finite P) (T : CopyScheme (LineLang L) J P c),
      ContainsCopy T K H
/-- The four conditions of the linear order theorem, in the order of the statement. -/
theorem linear_orders [Finite (Σ n, L n)] {K : Structures L}
    (fin : ∀ X D, K X D → Finite X) (arity : ∀ n, L n → n ≤ 2) :
    (BoundedTwinWidth K ↔ JointLines K) ∧
    (JointLines K ↔ LinearMatchingCover K) ∧
    (LinearMatchingCover K ↔ LinearCover K) := by sorry
def HasHalf (K : Structures L) (T : GraphScheme L P c) (n : ℕ) :=
  ∃ (X : Type) (_ : Finite X) (D : StructureOn L X), K X D ∧ ∃ (M : P → Finset X)
    (f : (Fin n ⊕ Fin n) ≃ {z // ChosenDomain T D M z}),
      ∀ i j, ChosenGraph T D M (f i).val (f j).val ↔ Half n i j
def HalfStable (K : Structures L) :=
  ∀ c : ℕ, 0 < c → ∀ P : Type, [Finite P] → ∀ T : GraphScheme L P c, ∃ n, ¬ HasHalf K T n
def StableReductCover (H : Structures J) :=
  ∃ (L : ℕ → Type) (_ : Finite (Σ n, L n)) (A : TreeFamily L),
    (∀ X D O, A X D O → Finite X ∧ ForestOrder O) ∧
    HalfStable (PlainFamily A) ∧ MonadicallyDependent (JointFamily A) ∧
    ∃ (c : ℕ) (_ : 0 < c) (P : Type) (_ : Finite P) (T : CopyScheme (LineLang L) J P c),
      ContainsCopy T (JointFamily A) H
/-- Theorem D with the half-graph and joint-dependence definitions. -/
theorem reduct_equivalence (H : Structures J) :
    (StableReductCover H ↔ SparseOrderCover H) ∧
    (SparseOrderCover H ↔ MatchingOrderCover H) ∧
    (MatchingOrderCover H ↔ StableReductCover H) := by sorry
end
section
variable {L : ℕ → Type} [Fintype (PositiveSymbols L)] {X : Type}
def Selected (S : ℕ → SchemeData L) (D : StructureOn L X) (i : ℕ) :=
  (IsEmpty X ∧ i = 0) ∨ (Nonempty X ∧ ∃ k, FirstPass S D k ∧ i = k+1)
def DecodedAt (S : ℕ → SchemeData L) (k : ℕ) (D : StructureOn L X) (i : Fin (k+2)) :=
  Selected S D i ∧
  CorrectGraph (IndexedHost (WithEmpty S) D i) (SharedReader (WithEmpty S) (k+1))
    D (LocalPoint (WithEmpty S i).desc D)
def ScheduledHosts (S : ℕ → SchemeData L) (K : Structures L) (Y : Type) (G : Y → Y → Prop) :=
  ∃ (X : Type) (_ : Finite X) (D : StructureOn L X) (i : ℕ), K X D ∧ Selected S D i ∧
    (⟨Y,G⟩ : Σ W : Type, W → W → Prop) =
    ⟨SchemeVertex (WithEmpty S i) D,(BuiltHost (WithEmpty S i).desc D).binary ()⟩
def CommonDecoder (S : ℕ → SchemeData L) (k : ℕ) (K : Structures L) :=
  Finite (IndexPalette (fun i : Fin (k+2) => SchemeColors (WithEmpty S i))) ∧
  NowhereDense (ScheduledHosts S K) ∧
  (∀ Y G, ScheduledHosts S K Y G → Finite Y ∧ Simple G) ∧
  ∀ (X : Type) [Finite X] (D : StructureOn L X), K X D →
    ∃ i : Fin (k+2), DecodedAt S k D i ∧
      ScheduledHosts S K _ ((IndexedHost (WithEmpty S) D i).binary ()) ∧
      ∀ j, Selected S D j → i.val = j
end
section
variable {L : ℕ → Type} {K : Structures L} [Fintype (PositiveSymbols L)] {X : Type} {S : ℕ → SchemeData L} {D : StructureOn L X} {h : LadderBook L} {k : ℕ} (u : ∀ X D, Gamma h X D → PassesAt S D k) (m : ∀ X D, K X D → Nonempty X → Gamma h X D)
include m u in
theorem direct_uniform [Finite X] (e : K X D) :
    ∃ i : Fin (k+2), DecodedAt S k D i ∧
      ScheduledHosts S K _ ((IndexedHost (WithEmpty S) D i).binary ()) := by sorry
include m u in
theorem direct_sparse : NowhereDense (ScheduledHosts S K) := by sorry
end
variable {J : ℕ → Type} in
theorem transduction_encoder [Fintype (PositiveSymbols J)] [Encodable (Σ n, J n)]
    [Encodable (PositiveSymbols J)] [Finite (J 0)] {w : ℕ} (a : Fits J w) {K : Structures J}
    (fin : ∀ X D, K X D → Finite X) (low : HalfStable K) :
    ∃ k, CommonDecoder (UniversalSchedule a) k K := by sorry
end
end
end SparseFO
