module
public import SparseFO.FeedLevels
public import SparseFO.FeedText

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} {t w u b : ℕ}

abbrev Installer (L : ℕ → Type) := Σ G : SchemeData L, SchemeWiring G

def installFile (P : FiledBook L t w) (l : Fin t → ℕ)
    (v : ∀ i, FiledEntry P.1 l i)
    (g : Fin u → FiledTable L t w Unit)
    (h : Option (Fin b) → FiledTable L t w TwoRoles)
    (m : ℕ)
    (q : ∀ j : PositiveSymbols L, Sentence (Fin t ⊕ Fin u) (Option (Fin b)) Empty (j.1+1)) :
    Installer L :=
  ⟨WrittenScheme L (u := u) (b := b)
    ⟨P.1,l,fun i => (v i).1,fun i => (g i).1,fun i => (h i).1,fun _ => m+1,
      fun _ => Nat.succ_pos _,fun n r => q ⟨n,r⟩⟩,
    by dsimp only [WrittenScheme]; exact { data := ⟨P.2,fun i => (v i).2,fun i => (g i).2,fun i => (h i).2⟩ }⟩

variable [Encodable (Σ n, L n)]

def mount (P : FiledBook L t w) (l : Fin t → ℕ) (s : Fin t → EntryData t)
    (g : Fin u → ℕ) (h : Option (Fin b) → ℕ) (m : ℕ) (p : PositiveSymbols L → FormulaCode) :=
  (listEntries P.2 l s).map fun v =>
    installFile P l v (fun j => filedTable L t w Unit (g j)) (fun j => filedTable L t w TwoRoles (h j))
      m (fun j => TextOf _ _ j.1 (p j))

def mountData (w : ℕ) (z : WrittenData L t u b) :=
  let (i,d,r,l,s,g,h,m,p) := z
  mount (filedBook L t w i d r) l s g h m p

variable [Fintype (PositiveSymbols L)] [ReadableKey (Σ n, L n)]

def putMount (P : FiledBook L t w) (l : Fin t → ℕ) (s : Fin t → EntryData t)
    (g : Fin u → ℕ) (h : Option (Fin b) → ℕ) (m : ℕ) (p : PositiveSymbols L → FormulaCode) :
    Stock (mount P l s g h m p) := by
  let fg := fun j => filedTable L t w Unit (g j)
  let fh := fun j => filedTable L t w TwoRoles (h j)
  let q := fun j : PositiveSymbols L => TextOf (Fin t ⊕ Fin u) (Option (Fin b)) j.1 (p j)
  refine (putEntries P.2 l s).read (f := fun y => y.map fun v => installFile P l v fg fh m q) ?_
  rintro (_|v)
  · exact .store none
  let x := Stock.family (v := fg) fun j => putTable L t w Unit (g j)
  let y := Stock.family (v := fh) fun j => putTable L t w TwoRoles (h j)
  exact (x.pair y Prod.mk).read
    (f := fun pair => some (installFile P l v pair.1 pair.2 m q)) fun pair =>
      (textFamily (Fin t ⊕ Fin u) (Option (Fin b)) p).raise fun f =>
        some (installFile P l v pair.1 pair.2 m f)

def putData (w : ℕ) (z : WrittenData L t u b) : Stock (mountData w z) := by
  rcases z with ⟨i,d,r,l,s,g,h,m,p⟩
  exact (putBook L t w i d r).read (f := fun P => mount P l s g h m p) fun P =>
    putMount P l s g h m p

end SparseFO
