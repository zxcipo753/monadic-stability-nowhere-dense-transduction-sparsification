module
public import SparseFO.FeedTables

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} [Encodable (Σ n, L n)] {t w : ℕ}

abbrev FiledEntry (P : SortBook L (Fin t) (Fin (w+1))) (l : Fin t → ℕ) (i : Fin t) :=
  Σ e : SortEntry P l i, Wiring (EntryCheck e)

variable {P : SortBook L (Fin t) (Fin (w+1))} (d : BookWiring P)
  (l : Fin t → ℕ) (i : Fin t)

def fileEntry (z : EntryData t) : Option (FiledEntry P l i) :=
  if h : (ParseEntry P l i z).isSome then some ⟨_,wireEntry d l i z h⟩ else none

def pairCell (x y : Fin t) (m : ℕ) (s : l x < l i ∧ l y < l i ∧ 0 < m)
    (a : FiledTable L t w TripleSlot) : FiledEntry P l i :=
  ⟨.pair x y m a.1 s.1 s.2.1 s.2.2,
    .conj (wireTyped d a.2 _) (wirePair d (wireLift d a.2) _ _ _ _)⟩

def manyCell (x : Fin t) (k m : ℕ) (s : l x < l i ∧ 0 < m ∧ 2*m ≤ k+1)
    (a : FiledTable L t w (Fin k ⊕ Unit)) : FiledEntry P l i :=
  ⟨.many x k m a.1 s.1 s.2.1 s.2.2,
    .conj (wireTyped d a.2 _) (wireMany d (wireLift d a.2) _ _ _)⟩

omit [Encodable (Σ n, L n)] in
theorem moved_entry {A : Type 1} (B : A → Type 1) {x y : Option A}
    (eq : x = y) (v : x.isSome) (w : y.isSome)
    (g : ∀ r : y.isSome, B (y.get r))
    (h : (∀ r : x.isSome, B (x.get r)) = (∀ r : y.isSome, B (y.get r))) :
    (Eq.mpr h g) v ≍ g w := by
  subst y
  rfl

theorem file_pair (x y : Fin t) (m n : ℕ) (s : l x < l i ∧ l y < l i ∧ 0 < m) :
    fileEntry d l i (.inr (.inl (x,y,m,n))) =
      some (pairCell d l i x y m s (filedTable L t w TripleSlot n)) := by
  simp only [fileEntry,wireEntry,ParseEntry,dite_eq_left s,Option.isSome_some,dite_true]
  apply congrArg some
  apply Sigma.ext
  · simp [s,pairCell,filedTable]
  let b := pairCell d l i x y m s (filedTable L t w TripleSlot n)
  have e : ParseEntry P l i (.inr (.inl (x,y,m,n))) = some b.1 := by
    simp [ParseEntry,s,b,pairCell,filedTable]
  exact moved_entry (fun a : SortEntry P l i => Wiring (EntryCheck a)) e
    (by rw [e]; rfl) rfl (fun _ => b.2) (by rw [e])

theorem file_many (x : Fin t) (k m n : ℕ) (s : l x < l i ∧ 0 < m ∧ 2*m ≤ k+1) :
    fileEntry d l i (.inr (.inr (x,k,m,n))) =
      some (manyCell d l i x k m s (filedTable L t w (Fin k ⊕ Unit) n)) := by
  simp only [fileEntry,wireEntry,ParseEntry,dite_eq_left s,Option.isSome_some,dite_true]
  apply congrArg some
  apply Sigma.ext
  · simp [s,manyCell,filedTable]
  let b := manyCell d l i x k m s (filedTable L t w (Fin k ⊕ Unit) n)
  have e : ParseEntry P l i (.inr (.inr (x,k,m,n))) = some b.1 := by
    simp [ParseEntry,s,b,manyCell,filedTable]
  exact moved_entry (fun a : SortEntry P l i => Wiring (EntryCheck a)) e
    (by rw [e]; rfl) rfl (fun _ => b.2) (by rw [e])

end SparseFO
