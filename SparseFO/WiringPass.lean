module
public import SparseFO.FiniteCompiler

@[expose] public section
open Function Finset
namespace SparseFO
open Encodable

abbrev FormPass := List FormOp × ℕ

def copyOps (p : List FormOp) : FormPass := (p,p.length+1)

def pasteOps (p q : FormPass) : FormPass :=
  (p.1 ++ q.1,p.2 + q.2 + p.1.length + 1)

def blockPass {I : Type} (f : I → FormPass) : List I → FormPass
  | [] => copyOps (equalOps 0 0)
  | j::l => pasteOps (pasteOps (f j) (blockPass f l)) (copyOps [.meet])

theorem block_pass {I : Type} {f : I → FormPass} {g : I → List FormOp}
    (e : ∀ i, (f i).1 = g i) (l : List I) :
    (blockPass f l).1 = blockOps g l := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [blockPass,blockOps,pasteOps,copyOps,e,ih]

variable {L : ℕ → Type} (c : SymbolIndex L)

/-- Count both the instructions inserted and the copies made by
concatenation. Even a pure renaming emits a token. -/
def wiringPass : {P V : Type} → {p : RealFO L P V} →
    Wiring p → (P → List ℕ) → (V → ℕ) → FormPass
  | _,_,_,@Wiring.eq _ _ _ i j,_,f => copyOps (equalOps (f i) (f j))
  | _,_,_,@Wiring.atom _ _ _ _ r v,_,f => copyOps (relationOps (c ⟨_,r⟩) (List.ofFn (f ∘ v)))
  | _,_,_,@Wiring.mark _ _ _ i j,m,f =>
    pasteOps (blockPass (fun k => copyOps (equalOps (f j) k ++ [.invert])) (m i)) (copyOps [.invert])
  | _,_,_,.neg d,m,f => pasteOps (wiringPass d m f) (copyOps [.invert])
  | _,_,_,.conj d e,m,f =>
    pasteOps (pasteOps (wiringPass d m f) (wiringPass e m f)) (copyOps [.meet])
  | _,_,_,@Wiring.allOf _ _ _ J _ _ _ d,m,f =>
    blockPass (fun j => wiringPass (d j) m f)
      ((List.finRange (Fintype.card J)).map fintypeEquivFin.symm)
  | _,_,_,@Wiring.ex _ _ _ J _ _ _ d,m,f =>
    pasteOps (wiringPass d (fun i => (m i).map (Fintype.card J + ·)) (NumberBlock f))
      (copyOps (List.replicate (Fintype.card J) .existsOne))
  | _,_,_,@Wiring.subst _ _ _ _ _ g h _ d,m,f =>
    pasteOps (copyOps [.rename]) (wiringPass d (m ∘ g) (f ∘ h))

theorem wiring_pass {P V : Type} {p : RealFO L P V}
    (d : Wiring p) (m : P → List ℕ) (f : V → ℕ) :
    (wiringPass c d m f).1 = printWiring c d m f := by
  induction d with
  | eq | atom => rfl
  | mark =>
    rw [wiringPass,printWiring]
    exact congrArg (· ++ [.invert]) (block_pass (fun _ => rfl) _)
  | neg _ ih | ex _ ih =>
    simp only [wiringPass,printWiring,pasteOps,copyOps,ih]
  | subst _ ih => rw [wiringPass,printWiring,pasteOps,ih]; rfl
  | conj _ _ ih jh => simp only [wiringPass,printWiring,pasteOps,copyOps,ih,jh]
  | allOf _ ih =>
    rw [wiringPass,printWiring]
    exact block_pass (fun j => ih j _ _) _

end SparseFO
