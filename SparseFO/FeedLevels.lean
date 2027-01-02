module
public import SparseFO.FeedEntries

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} [Encodable (Σ n, L n)] {t w : ℕ}
  {P : SortBook L (Fin t) (Fin (w+1))} (d : BookWiring P)
  (l : Fin t → ℕ)

def putEntry [ReadableKey (Σ n, L n)] (i : Fin t) (z : EntryData t) :
    Stock (fileEntry d l i z) := by
  rcases z with _|⟨x,y,m,n⟩|⟨x,k,m,n⟩
  · exact .store _
  · by_cases s : l x < l i ∧ l y < l i ∧ 0 < m
    · rw [file_pair _ _ _ _ _ _ _ s]
      exact (putTable L t w TripleSlot n).map fun a => some (pairCell d l i x y m s a)
    have e : (ParseEntry P l i (.inr (.inl (x,y,m,n)))).isSome ≠ true := by simp [ParseEntry,s]
    rw [fileEntry,dite_eq_right e]
    exact .store none
  by_cases s : l x < l i ∧ 0 < m ∧ 2*m ≤ k+1
  · rw [file_many _ _ _ _ _ _ _ s]
    exact (putTable L t w (Fin k ⊕ Unit) n).map fun a => some (manyCell d l i x k m s a)
  have e : (ParseEntry P l i (.inr (.inr (x,k,m,n)))).isSome ≠ true := by simp [ParseEntry,s]
  rw [fileEntry,dite_eq_right e]
  exact .store none

def collectEntries (v : ∀ i, Option (FiledEntry P l i)) :=
  if h : ∀ i, (v i).isSome then some (fun i => (v i).get (h i)) else none

def listEntries (s : Fin t → EntryData t) :=
  if h : ∀ i, (ParseEntry P l i (s i)).isSome then
    some (fun i => (⟨_,wireEntry d l i (s i) (h i)⟩ : FiledEntry P l i)) else none

theorem entries_match (s : Fin t → EntryData t) :
    collectEntries l (fun i => fileEntry d l i (s i)) = listEntries d l s := by
  by_cases h : ∀ i, (ParseEntry P l i (s i)).isSome
  · have eq (i) : fileEntry d l i (s i) =
        some (⟨_,wireEntry d l i (s i) (h i)⟩ : FiledEntry P l i) := by
      rw [fileEntry,dite_eq_left (h i)]
    rw [listEntries,dite_eq_left h,funext eq,collectEntries,dite_eq_left (by intro; rfl)]
    rfl
  have u : ¬∀ i, (fileEntry d l i (s i)).isSome = true := by
    intro a
    apply h
    intro i
    specialize a i
    unfold fileEntry at a
    split at a
    · assumption
    contradiction
  rw [listEntries,dite_eq_right h,collectEntries,dite_eq_right u]

def putEntries [ReadableKey (Σ n, L n)] (s : Fin t → EntryData t) :
    Stock (listEntries d l s) :=
  ((Stock.family (v := fun i => fileEntry d l i (s i))
    (fun i => putEntry d l i (s i))).map (collectEntries l)).change (entries_match d l s)

end SparseFO
