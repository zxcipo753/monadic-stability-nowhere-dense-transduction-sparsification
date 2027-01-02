module
public import SparseFO.RowChannels
public import SparseFO.ScheduleWiring

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} {I A : Type} [Fintype I] [Fintype A] [Encodable I] [Encodable A]

def wireBoundary (b : Bool) (i : I) :
    Wiring (boundary (L := L) (A := A) b i) :=
  .subst (.neg (.conj (.neg (.ex .mark)) (.neg (.conj (.ex .mark)
    (.neg (.allOf fun _ => .neg (.conj .mark (.allOf fun _ => .mark))))))))

def wireWindow {live : I → Bare L A} {same : I → I → Bare L (A ⊕ A)}
    {test : I → RealFO L A A} (p : ∀ i, Wiring (live i))
    (q : ∀ i j, Wiring (same i j)) (r : ∀ i, Wiring (test i)) :
    Wiring (windowQuestion live same test) :=
  .neg (.allOf fun i => .neg (.ex (.subst
    (.conj (.neg (wireBoundary false i)) (.conj (wireBoundary true i)
      (.conj (.subst (p i)) (.conj (.subst (r i))
        (.neg (.neg (.allOf fun j => .neg (.ex (.conj
          (.subst (wireBoundary false j)) (.subst (q j i))))))))))))))

variable (G : SchemeData L) [e : SchemeWiring G]

def wireRequest : ∀ i, Wiring (rowQuestions G i)
  | .inl d => .ex (.conj (.allOf fun _ => .mark) (.subst (wireCell e.data d)))
  | .inr (.inl _) => wireWindow (wireDom e.data.book)
      (fun i j => wireCell e.data (.same i j)) (fun _ => wireAlways)
  | .inr (.inr (b,t)) => wireWindow (wireDom e.data.book)
      (fun i j => wireCell e.data (.same i j))
      (fun i => .ex (.conj (.allOf fun _ => .mark) (.subst (wireCell e.data (.edge t i b)))))

end SparseFO
