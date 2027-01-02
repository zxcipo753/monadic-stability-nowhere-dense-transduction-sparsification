module
public import SparseFO.BinderWiring
public import SparseFO.TestNumbers
public import SparseFO.PrintedQueries

@[expose] public section
open Function Encodable
namespace SparseFO
variable {L : ℕ → Type} {P V W : Type}

def wireAlways : Wiring (AlwaysFO L P V) := .allOf fun j => j.elim

def wireConst {b : Prop} [Decidable b] : Wiring (QConst (L := L) (V := V) b) := by
  unfold QConst
  split
  · exact wireAlways
  exact .neg wireAlways

def wireImp {p q : Bare L V} (u : Wiring p) (v : Wiring q) : Wiring (QImp p q) :=
  .neg (.conj u (.neg v))

def wireIff {p q : Bare L V} (u : Wiring p) (v : Wiring q) : Wiring (QIff p q) :=
  .conj (wireImp u v) (wireImp v u)

def wireEvery [Fintype V] [Encodable V] {p : Bare L V} (u : Wiring p) :
    Wiring (QEvery p) := .neg (.ex (.neg (.subst u)))

def wireList : {P V W : Type} → {p : RealFO L P V} → Wiring p → (m : P → List W) →
    (f : V → W) → Wiring (ListSub p m f)
  | _,_,_,_,.eq,_,_ => .eq
  | _,_,_,_,.atom,_,_ => .atom
  | _,_,_,_,.mark,_,_ => .neg (.allOf fun _ => .neg .eq)
  | _,_,_,_,.neg d,m,f => .neg (wireList d m f)
  | _,_,_,_,.conj d e,m,f => .conj (wireList d m f) (wireList e m f)
  | _,_,_,_,@Wiring.allOf _ _ _ J _ _ _ d,m,f => .allOf (J := J) fun j => wireList (d j) m f
  | _,_,W,_,@Wiring.ex _ _ _ J _ _ _ d,m,f =>
    .ex (wireList d (fun i => (m i).map (Sum.inr : W → J ⊕ W)) (Sum.map id f))
  | _,_,_,_,@Wiring.subst _ _ _ _ _ g h _ d,m,f => wireList d (m ∘ g) (f ∘ h)

variable [Encodable (Σ n, L n)] [Encodable P] [Encodable V]

def wireRel (a b : ℕ) : Wiring (DecodeRel L P V a b) := by
  unfold DecodeRel
  split
  · split
    · exact .atom
    exact wireAlways
  exact wireAlways

def wireDecode : {V : Type} → [Encodable V] → (p : FormulaCode) → Wiring (DecodeTest L P V p)
  | _,_,.eq _ _ => by
    rw [DecodeTest]
    split
    · exact .eq
    exact wireAlways
  | _,_,.rel _ _ => wireRel _ _
  | _,_,.bind 0 _ _ => by
    rw [DecodeTest]
    split
    · exact .mark
    exact wireAlways
  | V,_,.bind (k+1) _ p => .ex (wireDecode (V := Fin k ⊕ V) p)
  | _,_,.neg p => .neg (wireDecode p)
  | _,_,.both p q => .conj (wireDecode p) (wireDecode q)
  | _,_,.ex _ => wireAlways

def wireNumber (z : ℕ) : Wiring (TestNumber L P V z) :=
  wireDecode (FromNumber _ z (.eq 0 0))

def wireQuestion (z : QueryData) (n : ℕ) : Wiring (ForbidLadder (PrintedQuery L z) n) := by
  let q := PrintedQuery L z
  letI : Encodable (PrintedQuery L z).palette := (inferInstance : Encodable (Fin z.1))
  letI : Fintype (PrintedQuery L z).palette := (inferInstance : Fintype (Fin z.1))
  apply wireEvery
  exact .neg (.allOf fun i => .allOf fun j => wireIff
    (wireList (wireNumber (P := Fin z.1) (V := Fin 1 ⊕ Fin 1) z.2.1)
      (MarkList q n) (RowSlots q i j)) wireConst)

def wireForbid (j n : ℕ) : Wiring (ForbidLadder (PrintedQuestions L j) n) :=
  wireQuestion (FromNumber QueryData j ⟨0,0,Fin.elim0⟩) n

end SparseFO
