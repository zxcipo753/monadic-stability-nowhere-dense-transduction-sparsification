module
public import SparseFO.WiredEntries
public import SparseFO.OutputPrograms

@[expose] public section
open Function
namespace SparseFO
variable {L : ℕ → Type} {I A U B : Type} [DecidableEq I]
  [Fintype A] [Encodable A] [Fintype I] [Encodable I]
  {F : Description L I A U B}

structure DescriptionWiring (F : Description L I A U B) where
  book : BookWiring F.book
  steps : ∀ i, Wiring (EntryCheck (F.step i))
  colors : ∀ u, TableWiring (F.colors u)
  pairs : ∀ b, TableWiring (F.pairs b)

def wireUnary (d : DescriptionWiring F) : ∀ u, ExprWiring (UnaryExpr F u)
  | .inl _ => fun _ => wireConst
  | .inr u => wireLift d.book (d.colors u)

def wireRead (d : DescriptionWiring F) :
    {n : ℕ} → (p : Sentence (I ⊕ U) B Empty n) → ExprWiring (QRead F p)
  | _,.eq i j => wireEqual d.book i j
  | _,.unary u i => fun t => .subst (wireUnary d u (t ∘ Point i))
  | _,.binary b i j => fun t => .subst (wireLift d.book (d.pairs b) (t ∘ AtTwo i j))
  | _,.bit z => z.elim
  | _,.neg p => fun t => .neg (wireRead d p t)
  | _,.conj p q => fun t => .conj (wireRead d p t) (wireRead d q t)
  | _,.ex p => wireSome d.book (J := Unit)
      (p := QRename (QRead F p) (Fin.cases (.inl ()) Sum.inr)) (fun _ => .subst (wireRead d p _))

def wireCell (d : DescriptionWiring F) :
    (z : Cell I U B (L 0)) → Wiring (CellTest F z)
  | .live i => .subst (wireDom d.book i)
  | .same i j => .conj wireConst (.conj (.subst (wireDom d.book i))
      (.conj (.subst (wireDom d.book j)) (wireSame d.book i _ _)))
  | .mark i u => .subst (wireUnary d u (Point i))
  | .edge i j b => .subst (wireLift d.book (d.pairs b) (AtTwo i j))
  | .truth _ => .atom

variable [Fintype U] [Encodable U] [Fintype B] [Encodable B]
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]

def wireOK (d : DescriptionWiring F) : Wiring (LocalOK F) :=
  .conj (.conj (wireKernelCheck d.book) (.allOf d.steps))
    (.conj (.conj (.allOf fun u => wireInvariant d.book (d.colors u))
      (.allOf fun b => .conj (wireInvariant d.book (d.pairs b))
        (wireBan d.book (wireLift d.book (d.pairs b)) (F.bound b))))
      (.allOf fun u => wireEvery (wireIff
        (.subst (wireRead d (F.reader u.1 u.2) (fun _ => F.book.real))) .atom)))

end SparseFO
