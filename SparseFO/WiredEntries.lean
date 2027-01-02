module
public import SparseFO.WiredBooks

@[expose] public section
open Function
namespace SparseFO
variable {L : ℕ → Type} {I A J V : Type} {P : SortBook L I A}
  [DecidableEq I] [Fintype I] [Encodable I] [Fintype A] [Encodable A]
  [Fintype J] [Encodable J] [DecidableEq J]

def wireSupply (h : BookWiring P) {p : QExpr P (J ⊕ Unit)} (g : ExprWiring p)
    (i : I) (src : J → I) : Wiring (QSupply p i src) := by
  unfold QSupply
  apply wireFor h
  intro s
  apply wireImp wireConst
  exact wireSome h (p := QAnd (QAll fun j => QTag (.inl j) (src j)) p)
    (fun t => .conj (.allOf fun _ => wireConst) (g t)) s

def wireDetermines [Fintype V] [Encodable V] [DecidableEq V] (h : BookWiring P)
    {p : QExpr P V} (g : ExprWiring p) (f : J → V) (j : V) :
    Wiring (QDetermines p f j) := by
  unfold QDetermines
  apply wireFor h
  intro t
  apply wireImp
  · exact .conj (.subst (g _)) (.subst (g _))
  exact wireImp (.allOf fun _ => wireEqual h _ _ t) (wireEqual h _ _ t)

def wirePair (h : BookWiring P) {p : QExpr P TripleSlot} (g : ExprWiring p)
    (i l r : I) (s : ℕ) : Wiring (PairTests p i l r s) :=
  .conj (wireSupply h g i (AtTwo l r)) (.conj (wireDetermines h g Sum.inl (.inr ()))
    (.conj (.allOf fun j => wireDetermines h g Sum.inr (.inl j))
      (wireBan h (p := QPairDomain p) (wireSome h (p := QRename p Sum.swap)
        (fun _ => .subst (g _))) s)))

def wireMany {k : ℕ} (h : BookWiring P) {p : QExpr P (Fin k ⊕ Unit)} (g : ExprWiring p)
    (i l : I) (t : ℕ) : Wiring (ListTests p i l t) :=
  .conj (wireSupply h g i (fun _ => l))
    (.allOf fun s => wireDetermines h g (fun j : ↥s.val => .inl j.val) (.inr ()))

variable [Encodable (Σ n, L n)] {t w : ℕ}

def wireTableNumber (V : Type) [Fintype V] [DecidableEq V] [Encodable V] (n : ℕ) :
    TableWiring (TableNumber L t w V n) :=
  fun z => wireNumber (FromNumber ((V → Fin t) → ℕ) n (fun _ => 0) z)

def wireEntry {R : SortBook L (Fin t) (Fin (w+1))} (h : BookWiring R)
    (l : Fin t → ℕ) (i : Fin t) (z : EntryData t)
    (v : (ParseEntry R l i z).isSome) :
    Wiring (EntryCheck ((ParseEntry R l i z).get v)) := by
  revert v
  rcases z with a|⟨x,y,m,k⟩|⟨x,k,m,b⟩ <;> rw [ParseEntry]
  · by_cases e : i = R.real <;> (first | rw [dite_eq_left e] | rw [dite_eq_right e]) <;> intro v
    · exact wireConst
    contradiction
  · by_cases e : l x < l i ∧ l y < l i ∧ 0 < m <;> (first | rw [dite_eq_left e] | rw [dite_eq_right e]) <;> intro v
    · let g := wireTableNumber (L := L) (t := t) (w := w) TripleSlot k
      exact .conj (wireTyped h g _) (wirePair h (wireLift h g) _ _ _ _)
    contradiction
  by_cases e : l x < l i ∧ 0 < m ∧ 2*m ≤ k+1 <;> (first | rw [dite_eq_left e] | rw [dite_eq_right e]) <;> intro v
  · let g := wireTableNumber (L := L) (t := t) (w := w) (Fin k ⊕ Unit) b
    exact .conj (wireTyped h g _) (wireMany h (wireLift h g) _ _ _)
  contradiction

end SparseFO
