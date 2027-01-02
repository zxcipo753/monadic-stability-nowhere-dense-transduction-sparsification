module
public import SparseFO.WiredTests

@[expose] public section
open Function
namespace SparseFO
variable {L : ℕ → Type} {I A J V W : Type} {P : SortBook L I A}

structure BookWiring (P : SortBook L I A) where
  dom : ∀ i, Wiring (P.domain i)
  ker : ∀ i, Wiring (P.kernel i)

abbrev TableWiring (p : RawTable L I A V) := ∀ t, Wiring (p t)
abbrev ExprWiring [DecidableEq I] [Finite A] (p : QExpr P V) := TableWiring p.code

variable [DecidableEq I] [Fintype A] [Encodable A]

def wireDom (h : BookWiring P) (i : I) : Wiring (QDom P i) := by
  unfold QDom
  split
  · exact .allOf fun _ => .eq
  exact h.dom i

def wireKer (h : BookWiring P) (i : I) : Wiring (QKernel P i) := by
  unfold QKernel
  split
  · exact .eq
  exact h.ker i

def wireSame (h : BookWiring P) (i : I) (a b : A → V) : Wiring (QSame P i a b) :=
  .neg (.ex (.neg (wireIff
    (.conj (.subst (wireDom h i)) (.subst (wireKer h i)))
    (.conj (.subst (wireDom h i)) (.subst (wireKer h i))))))

def wireLegal (h : BookWiring P) [Fintype V] [Encodable V] (t : V → I) :
    Wiring (QLegal P t) := .allOf fun j => .subst (wireDom h (t j))

def wireEqual (h : BookWiring P) (i j : V) :
    ExprWiring (QEqual (P := P) i j) :=
  fun t => .conj wireConst (wireSame h (t i) _ _)

def wireLift (h : BookWiring P) [Fintype V] [Encodable V] {f : RawTable L I A V}
    (g : TableWiring f) : ExprWiring (QLift P f) :=
  fun t => .ex (.conj (.subst (wireLegal h t)) (.conj
    (.allOf fun j => wireSame h (t j) _ _) (.subst (g t))))

variable [Fintype I] [Encodable I]

def wireKernelCheck (h : BookWiring P) : Wiring (KernelCheck P) :=
  .allOf fun i => wireEvery (wireImp
    (.conj (.subst (wireDom h i)) (.subst (wireDom h i)))
    (wireIff (wireKer h i) (wireSame h i _ _)))

variable [Fintype J] [Encodable J] [DecidableEq J]

def wireSome (h : BookWiring P) {p : QExpr P (J ⊕ V)} (g : ExprWiring p) :
    ExprWiring (QSome p) := fun t =>
  .neg (.allOf fun s => .neg (.ex (.conj (.subst (wireLegal h s))
    (.subst (g (Sum.elim s t))))))

def wireFor (h : BookWiring P) {p : QExpr P J} (g : ExprWiring p) :
    Wiring (QFor p) :=
  .allOf fun s => wireEvery (wireImp (wireLegal h s) (g s))

def wireInvariant (h : BookWiring P) {f : RawTable L I A J} (g : TableWiring f) :
    Wiring (InvarianceCheck P f) :=
  .allOf fun s => wireEvery (wireImp (wireLegal h s) (wireIff (g s) (wireLift h g s)))

def wireTyped (h : BookWiring P) {f : RawTable L I A J} (g : TableWiring f) (t : J → I) :
    Wiring (TypedTable P f t) :=
  .conj (wireInvariant h g) (wireFor h (fun s => wireImp (wireLift h g s) (.allOf fun _ => wireConst)))

def wireBan (h : BookWiring P) {p : QExpr P TwoRoles} (g : ExprWiring p) (n : ℕ) :
    Wiring (QBan p n) := by
  unfold QBan
  apply wireFor h
  intro t
  apply wireImp
  · exact .conj (.allOf fun _ => .neg (wireEqual h _ _ t))
      (.allOf fun _ => .neg (wireEqual h _ _ t))
  exact .neg (.allOf fun _ => .allOf fun _ => .subst (g _))

end SparseFO
