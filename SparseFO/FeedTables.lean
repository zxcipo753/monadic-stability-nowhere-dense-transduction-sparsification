module
public import SparseFO.FeedTrees

@[expose] public section
open Function Finset
namespace SparseFO


open Encodable
variable (L : ℕ → Type) [Encodable (Σ n, L n)] [ReadableKey (Σ n, L n)] (t w : ℕ)

abbrev FiledBook (L : ℕ → Type) (t w : ℕ) :=
  Σ P : SortBook L (Fin t) (Fin (w+1)), BookWiring P

abbrev FiledTable (L : ℕ → Type) (t w : ℕ) (V : Type) :=
  Σ p : RawTable L (Fin t) (Fin (w+1)) V, TableWiring p

def filedBook (i : Fin t) (d r : Fin t → ℕ) : FiledBook L t w :=
  ⟨ReadBook L w i d r,⟨fun j => wireNumber (d j),fun j => wireNumber (r j)⟩⟩

def putBook (i : Fin t) (d r : Fin t → ℕ) : Stock (filedBook L t w i d r) :=
  let a := Stock.family (v := fun j => (⟨_,wireNumber (d j)⟩ : WiredTree L Empty (Fin (w+1))))
    fun j => feedTree L _ (d j)
  let b := Stock.family (v := fun j =>
    (⟨_,wireNumber (r j)⟩ : WiredTree L Empty (Fin (w+1) ⊕ Fin (w+1))))
    fun j => feedTree L _ (r j)
  a.pair b fun x y =>
    (⟨⟨i,0,fun j => (x j).1,fun j => (y j).1⟩,⟨fun j => (x j).2,fun j => (y j).2⟩⟩ :
      FiledBook L t w)

variable (V : Type) [Fintype V] [Encodable V] [DecidableEq V] [ReadableKey V]

def filedTable (n : ℕ) : FiledTable L t w V := ⟨_,wireTableNumber V n⟩

def tableOfKeys (v : (V → Fin t) → ℕ) : FiledTable L t w V :=
  ⟨fun z => TestNumber _ _ _ (v z),fun z => wireNumber (v z)⟩

def putTable (n : ℕ) : Stock (filedTable L t w V n) :=
  ((readKey ((V → Fin t) → ℕ) n).map (fun x => x.getD (fun _ => 0))).openField
    (f := tableOfKeys L t w V) fun v =>
      (Stock.family (v := fun z => (⟨_,wireNumber (v z)⟩ : WiredTree L Empty (V × Fin (w+1))))
        (fun z => feedTree L _ (v z))).map fun x =>
          (⟨fun z => (x z).1,fun z => (x z).2⟩ : FiledTable L t w V)

end SparseFO
