module
public import SparseFO.RackUniform

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {K : Structures L} {X P V : Type}

def prefixBook (h : LadderBook L) : LadderBook L :=
  fun P _ f => h (Option P) (inPiece f)

def restrictWire : {P V : Type} → {f : RealFO L P V} → Wiring f → Wiring (inPiece f)
  | _,_,_,.eq => .eq
  | _,_,_,.atom => .atom
  | _,_,_,.mark => .mark
  | _,_,_,.neg d => .neg (restrictWire d)
  | _,_,_,.conj d e => .conj (restrictWire d) (restrictWire e)
  | _,_,_,@Wiring.allOf _ _ _ J _ _ _ d => .allOf (J := J) fun i => restrictWire (d i)
  | _,_,_,@Wiring.ex _ _ _ J _ _ _ d =>
    .ex (J := J) (.conj (.allOf fun _ => .mark) (restrictWire d))
  | _,_,_,.subst d => .subst (restrictWire d)

theorem prefix_gamma (h : LadderBook L) (sub : ∀ X D, K X D → Nonempty X → Gamma h X D)
    [Finite X] (D : StructureOn L X) (mem : PiecesOf K X D) (z : Nonempty X) :
    Gamma (prefixBook h) X D := by
  let _ := Fintype.ofFinite X
  obtain ⟨Y,E,f,g,b⟩ := mem
  refine ⟨z,?_⟩
  rintro P _ p M ⟨a,c,q⟩
  apply (sub _ _ g (z.map f)).2 (Option P) (inPiece p) (pieceMarks f M)
  refine ⟨fun i => f ∘ a i,fun i => f ∘ c i,?_⟩
  intro i j
  have u : Sum.elim (f ∘ a i) (f ∘ c j) = f ∘ Sum.elim (a i) (c j) := by
    funext t; cases t <;> rfl
  rw [Evaluate,u,on_piece D _ f b]
  exact q i j

variable [ShelfKeys L] {k : ℕ} (a : Fits L (k+1)) (h : LadderBook L)

def restrictedQuery (L : ℕ → Type) [ShelfKeys L] (i : ℕ) :=
  inPiece (PrintedQuestions L i).test

def restrictedWire (L : ℕ → Type) [ShelfKeys L] (i : ℕ) :
    Wiring (restrictedQuery L i) :=
  let z := FromNumber QueryData i ⟨0,0,Fin.elim0⟩
  restrictWire (wireNumber (P := Fin z.1) z.2.1)

theorem restricted_query (i : ℕ) :
    QueryReplies (prefixBook h) i =
      h (Option (PrintedQuestions L i).palette) (restrictedQuery L i) := rfl

variable [PagePlan]

theorem prefix_certificate (fin : ∀ X D, K X D → Finite X)
    (sub : ∀ X D, K X D → Nonempty X → Gamma h X D) (r : ℕ) :
    CommonDecoder (UniversalSchedule a) (rackCut a (prefixBook h)) (PiecesOf K) ∧
    ∀ m (D : InputFamily L m), PiecesOf K _ (inputFamily D) →
      ∀ q t, rackProgram k L a m D q t →
        CommonReadout a (rackCut a (prefixBook h)) D q ∧
        ¬ CliqueMinor (q.2.graph.binary ()) r (rackBan a (prefixBook h) r) := by
  have g : ∀ X D, PiecesOf K X D → Nonempty X → Gamma (prefixBook h) X D :=
    fun _ D mem => @prefix_gamma L K _ h sub (pieces_finite fin _ _ mem) D mem
  obtain ⟨t,_,s⟩ := physical_certificate a (prefixBook h) r g
  exact ⟨t,s⟩

end SparseFO
