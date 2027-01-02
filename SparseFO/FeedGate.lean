module
public import SparseFO.FeedScheme

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} [Encodable (Σ n, L n)] {t w u b : ℕ}

theorem list_bad {P : SortBook L (Fin t) (Fin (w+1))} (d : BookWiring P)
    (l : Fin t → ℕ) (s : Fin t → EntryData t)
    (bad : ¬ ∀ i, (ParseEntry P l i (s i)).isSome = true) :
    listEntries d l s = none := by rw [listEntries,dite_eq_right bad]

theorem list_good {P : SortBook L (Fin t) (Fin (w+1))} (d : BookWiring P)
    (l : Fin t → ℕ) (s : Fin t → EntryData t)
    (good : ∀ i, (ParseEntry P l i (s i)).isSome = true) :
    listEntries d l s = some (fun i => (⟨_,wireEntry d l i (s i) (good i)⟩ : FiledEntry P l i)) := by
  rw [listEntries,dite_eq_left good]

theorem not_mounted (z : WrittenData L t u b) (e : DecodeWritten L w z = none) :
    mountData w z = none := by
  rcases z with ⟨i,d,r,l,s,g,h,m,p⟩
  simp only [DecodeWritten,GatherSteps] at e
  simp only [mountData,mount]
  split at e
  · contradiction
  next bad => rw [list_bad (filedBook L t w i d r).2 l s bad]; rfl

theorem was_mounted (z : WrittenData L t u b) (G : SchemeData L)
    (e : DecodeWritten L w z = some G) :
    mountData w z = some ⟨G,wireWritten z G e⟩ := by
  rcases z with ⟨i,d,r,l,s,g,h,m,p⟩
  have eq := e
  simp only [DecodeWritten,GatherSteps] at eq
  split at eq
  · next good =>
      cases eq
      simp only [mountData,mount]
      rw [list_good (filedBook L t w i d r).2 l s good,Option.map_some]
      congr 1
      apply Sigma.ext
      · rfl
      simp only [wireWritten,good,implies_true,dite_true]
      rfl
  contradiction

end SparseFO
