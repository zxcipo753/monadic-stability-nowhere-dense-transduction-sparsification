module
public import SparseFO.SharesSearch

@[expose] public section
open Function Finset
namespace SparseFO

variable {m b k n : ℕ} {U P W I : Type}

/-- The graph is numbered by its producer. No new vertex numbering
is selected here. The binder orders are internal to the graph program. -/
noncomputable def mountBits (v : Fin n ≃ W) (G : Facts U Unit Empty W) : BitStore := by
  classical
  exact storeMarks (Equiv.refl (Fin n)) (fun i j => decide (indexedEdge v G i j))

theorem mount_bits (v : Fin n ≃ W) (G : Facts U Unit Empty W) :
    ShowsGraph (mountBits v G) (indexedEdge v G) := by
  classical
  intro i j
  simp [mountBits,storeMarks,readStore,rowRead]

/-- A binder enumeration fixes the internal order of each finite
page. Charges below are uniform in this choice. No enumeration
information is needed to run the Boolean program. -/
class PagePlan where
  order : ∀ {P : Type} (n : ℕ) (g : BitStore) (p : GraphQuestion P 0), SheetOrder n g p

noncomputable instance defaultPages : PagePlan :=
  ⟨fun n g p => (binderFiles (observedCode n g p).1).out⟩

variable [PagePlan]

def tabOrder (n : ℕ) (g : BitStore) (p : GraphQuestion P 0) : SheetOrder n g p :=
  PagePlan.order n g p

variable (v : Fin n ≃ W) (G : Facts U Unit Empty W) (z : Fin m → W)
    (F : I → Feed (GraphQuestion (U ⊕ P) 0)) (h : U ⊕ P ≃ Fin k)

noncomputable def mountOrders : ShelfFiles F n (mountBits v G) :=
  fun j => tabOrder _ _ (F j).result

noncomputable def mountBank : I → Channel P m :=
  shelfReplies h (shelfPage F h n _ (mountOrders v G F)) (indexedMarks v G)
    (copyBack (v.symm ∘ z))

noncomputable def mountTime [Fintype I] :=
  shelfMoves F h n _ (mountOrders v G F) (v.symm ∘ z)

variable {L : ℕ → Type}

theorem mount_bank [Fintype I] (p : I → RealFO L P Empty)
    {K : ∀ X : Type, (X → X → Prop) → Prop} (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m n (W : Type) (v : Fin n ≃ W) (D : StructureOn L (Fin m))
      (G : Facts U Unit Empty W) (z : Fin m → W), Injective z →
      (∀ i, ReadsThrough D G z (p i) (F i).result) →
      K _ (G.binary ()) → Simple (G.binary ()) →
      ShelfTrace F h n (mountBits v G) (mountOrders v G F) ∧
      (mountTime v G z F h:ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
      Responds D p (mountBank v G z F h) (C*((n:ℝ)+1)^(1+ε)) := by
  obtain ⟨C,c,t⟩ := shelf_program F h (subgraph_sparse nd) pos
  refine ⟨C+1,by positivity,?_⟩
  intro m n W v D G z inj read mem s
  let E := indexedEdge v G
  have a : SubgraphFamily K _ E := ⟨_,_,v.toEmbedding,mem,fun _ _ u => u⟩
  have j : Simple E := ⟨fun _ => s.1 _,fun _ _ => s.2 _ _⟩
  obtain ⟨tr,setup,run⟩ := t n E a j _ (mount_bits v G) (mountOrders v G F)
  refine ⟨tr,?_,?_⟩
  · rw [mountTime,shelfMoves,Nat.cast_add,add_mul,one_mul]
    exact add_le_add setup (shelf_extra _ (v.symm.injective.comp inj) pos)
  intro i M
  simp only [mountBank,shelfReplies,copy_colors v G z inj M]
  obtain ⟨ok,cost⟩ := run i (indexedMarks v (markedHost G z M))
  have y := indexed_truth v (markedHost G z M) (F i).result Fin.elim0
  rw [show v ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → W) from funext fun j => j.elim0] at y
  exact ⟨ok.trans (y.trans ((read i).2 M)),cost.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (by positivity))⟩

variable (Q : ℕ → GraphQuestion (U ⊕ Empty) 0) (f : U ⊕ Empty ≃ Fin b)
    (work : ℕ → ℕ)

noncomputable def mountGuards : GuardOrder Q n (mountBits v G) :=
  fun i => tabOrder _ _ (Q i)

noncomputable def mountTest :=
  guardReply Q f work n (mountBits v G)
    (indexedMarks v (markedHost G z (Empty.elim : Empty → Finset (Fin m)))) (mountGuards v G Q)

theorem mount_trace [Fintype I] {i : ℕ} {A : ℝ}
    (tr : ShelfTrace F h n (mountBits v G) (mountOrders v G F))
    (finish : let M := indexedMarks v (markedHost G z (Empty.elim : Empty → Finset (Fin m)))
      FinishesGuard Q f work (indexedEdge v G) M i A) :
    ∃ t, GuardRun (mountTest v G z Q f work) 0 t i ∧
      SharesSearch G z Q f work F h i (mountBank v G z F h) (mountTime v G z F h) t ∧
      (t:ℝ) ≤ A := by
  obtain ⟨ev,t,run,out,bound⟩ := finish _ (mount_bits v G) (mountGuards v G Q)
  exact ⟨t,run,⟨n,v,_,mountGuards v G Q,mountOrders v G F,mount_bits v G,ev,
    run,out,tr,copy_back _,rfl,rfl⟩,bound⟩

end SparseFO
