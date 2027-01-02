module
public import SparseFO.FeedRecords

@[expose] public section
open Function Finset
namespace SparseFO


open Encodable
variable {L : ℕ → Type} {P V : Type}

abbrev WiredTree (L : ℕ → Type) (P V : Type) := Σ p : RealFO L P V, Wiring p

def wiredTrue : WiredTree L P V := ⟨_,wireAlways⟩

def readEqual (a b : Option V) : WiredTree L P V :=
  match a,b with
  | some x,some y => ⟨_,.eq (i := x) (j := y)⟩
  | _,_ => wiredTrue

def readMark (z : Option (P × V)) : WiredTree L P V :=
  match z with
  | some (i,j) => ⟨_,.mark (i := i) (j := j)⟩
  | none => wiredTrue

variable [Encodable (Σ n, L n)] [Encodable P] [Encodable V]

def treeOf (L : ℕ → Type) [Encodable (Σ n, L n)] (P V : Type) [Encodable P] [Encodable V]
    (p : FormulaCode) : WiredTree L P V :=
  ⟨_,wireDecode p⟩

omit [Encodable (Σ n, L n)] [Encodable P] [Encodable V] in
theorem true_wiring (d : Wiring (AlwaysFO L P V)) : d = wireAlways := by
  let ft := (inferInstance : Fintype Empty)
  let et := (inferInstance : Encodable Empty)
  cases d with
  | @allOf _ _ _ t e _ f =>
    have s : t = ft := Subsingleton.elim _ _
    have u : e = et := by
      rcases e with ⟨a,g,h⟩
      have eq : g = fun _ => none := by
        funext n
        cases g n with
        | none => rfl
        | some x => exact x.elim
      subst g
      have v : a = et.encode := funext fun i => i.elim
      subst a
      rfl
    subst t e
    exact congrArg (Wiring.allOf (p := Empty.elim)) (funext fun i => i.elim)

omit [Encodable (Σ n, L n)] [Encodable P] [Encodable V] in
theorem tree_unique {p : RealFO L P V} (x : WiredTree L P V) (d : Wiring p)
    (h : x.1 = p) (u : ∀ e : Wiring p, e = d) : x = ⟨p,d⟩ := by
  rcases x with ⟨a,b⟩
  cases h
  exact congrArg (Sigma.mk a) (u b)

theorem tree_equal (a b : ℕ) : treeOf L P V (.eq a b) = readEqual (decode a) (decode b) := by
  unfold readEqual
  split
  · refine tree_unique _ _ ?_ (by intro d; cases d; rfl)
    simp_all [treeOf,DecodeTest]
  refine tree_unique _ _ ?_ true_wiring
  simp_all [treeOf,DecodeTest]

theorem tree_mark (l : List ℕ) (p : FormulaCode) :
    treeOf L P V (.bind 0 l p) = readMark (decode (l.headD 0)) := by
  unfold readMark
  split
  · refine tree_unique _ _ ?_ (by intro d; cases d; rfl)
    simp_all only [treeOf,DecodeTest]
  refine tree_unique _ _ ?_ true_wiring
  simp_all only [treeOf,DecodeTest]

def readAtom (z : Option (Σ n, L n)) (b : ℕ) : WiredTree L P V :=
  match z with
  | some ⟨k,r⟩ => match (decode b : Option (Fin k → V)) with
    | some f => ⟨_,.atom (r := r) (g := f)⟩
    | none => wiredTrue
  | none => wiredTrue

theorem tree_atom (a : ℕ) (l : List ℕ) :
    treeOf L P V (.rel a l) = readAtom (decode a) (l.headD 0) := by
  unfold readAtom
  split
  · split
    · refine tree_unique _ _ ?_ (by intro d; cases d; rfl)
      simp_all [treeOf,DecodeTest,DecodeRel]
    refine tree_unique _ _ ?_ true_wiring
    simp_all [treeOf,DecodeTest,DecodeRel]
  refine tree_unique _ _ ?_ true_wiring
  simp_all [treeOf,DecodeTest,DecodeRel]

end SparseFO
