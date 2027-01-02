module
public import SparseFO.FeedAtoms

@[expose] public section
open Function Finset
namespace SparseFO


open Encodable
variable {L : ℕ → Type} {P V : Type} [Encodable (Σ n, L n)]
  [ReadableKey (Σ n, L n)] [Encodable V] [ReadableKey V]

def feedRel (a : ℕ) (l : List ℕ) : Stock (treeOf L Empty V (.rel a l)) := by
  rw [tree_atom]
  refine (readKey (Σ n, L n) a).openField (f := fun z => readAtom z (l.headD 0)) ?_
  rintro (_|⟨k,r⟩)
  · exact .store wiredTrue
  exact (readKey (Fin k → V) (l.headD 0)).raise fun z =>
    (match z with
     | some g => ⟨_,.atom (r := r) (g := g)⟩
     | none => wiredTrue : WiredTree L Empty V)

def joinWires (x y : WiredTree L P V) : WiredTree L P V := ⟨_,.conj x.2 y.2⟩

def feedTest (L : ℕ → Type) [Encodable (Σ n, L n)] [ReadableKey (Σ n, L n)] :
    (V : Type) → [Encodable V] → [ReadableKey V] →
    (p : FormulaCode) → Stock (treeOf L Empty V p)
  | V,_,_,.eq i j =>
    ((readKey V i).pair (readKey V j) Prod.mk).raise (fun z => readEqual z.1 z.2)
      |>.change (tree_equal i j).symm
  | _,_,_,.rel a l => feedRel a l
  | V,_,_,.bind 0 l p =>
    ((readKey (Empty × V) (l.headD 0)).raise readMark).change (tree_mark l p).symm
  | V,_,_,.bind (k+1) _ p => (feedTest L (Fin k ⊕ V) p).map fun v =>
      (⟨_,Wiring.ex v.2⟩ : WiredTree L Empty V)
  | _,_,_,.ex _ => .store wiredTrue
  | V,_,_,.neg p =>
    (feedTest L V p).map fun v => (⟨_,Wiring.neg v.2⟩ : WiredTree L Empty V)
  | V,_,_,.both p q => (feedTest L V p).pair (feedTest L V q) joinWires

def feedTree (L : ℕ → Type) [Encodable (Σ n, L n)] [ReadableKey (Σ n, L n)]
    (V : Type) [Encodable V] [ReadableKey V] (n : ℕ) :
    Stock (⟨_,wireNumber n⟩ : WiredTree L Empty V) :=
  ((readKey FormulaCode n).map (fun x => x.getD (.eq 0 0))).openField
    (f := treeOf L Empty V) (feedTest L V)

end SparseFO
