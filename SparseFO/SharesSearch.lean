module
public import SparseFO.ShelfMount

@[expose] public section
open Function Finset
namespace SparseFO


variable {P I W U : Type} {m b k : ℕ} (G : Facts U Unit Empty W) (z : Fin m → W)
  (Q : ℕ → GraphQuestion (U ⊕ Empty) 0) (f : U ⊕ Empty ≃ Fin b) (work : ℕ → ℕ)
  (F : I → Feed (GraphQuestion (U ⊕ P) 0)) (h : U ⊕ P ≃ Fin k) [Fintype I]
  (i : ℕ) (r : I → Channel P m) (d : ℕ)

def SharesSearch (t : ℕ) :=
  ∃ (n : ℕ) (v : Fin n ≃ W) (g : BitStore) (u : GuardOrder Q n g) (w : ShelfFiles F n g),
    let M := indexedMarks v (markedHost G z (Empty.elim : Empty → Finset (Fin m)))
    let q := guardReply Q f work n g M u
    let pos := v.symm ∘ z
    ShowsGraph g (indexedEdge v G) ∧
    (∀ j ≤ i, GuardEvidence Q f n g M u j) ∧
    GuardRun q 0 t i ∧ ReachesOutput (guardNext q) 0 (i+1) i ∧
    ShelfTrace F h n g w ∧
    (∀ j, SeekPosition pos j (List.finRange m)
      (positionVisits pos j (List.finRange m)) (copyBack pos j)) ∧
    r = shelfReplies h (shelfPage F h n g w) (indexedMarks v G) (copyBack pos) ∧
    d = shelfMoves F h n g w pos

theorem shares_search {A : ℝ} (install : ShelfBuilt F h G z r d)
    (finish : ∀ n (v : Fin n ≃ W),
      let M := indexedMarks v (markedHost G z (Empty.elim : Empty → Finset (Fin m)))
      FinishesGuard Q f work (indexedEdge v G) M i A) :
    ∃ t, SharesSearch G z Q f work F h i r d t ∧ (t:ℝ) ≤ A := by
  obtain ⟨n,v,g,w,bits,tr,seek,rr,dd⟩ := install
  let u : GuardOrder Q n g := fun j => (binderFiles (observedCode n g (Q j)).1).out
  obtain ⟨proof,t,run,out,bt⟩ := finish n v g bits u
  exact ⟨t,⟨n,v,g,u,w,bits,proof,run,out,tr,seek,rr,dd⟩,bt⟩

end SparseFO
