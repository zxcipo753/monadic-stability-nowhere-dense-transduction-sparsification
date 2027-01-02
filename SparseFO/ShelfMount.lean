module
public import SparseFO.CopyLookup
public import SparseFO.ShelfProgram
public import SparseFO.GuardHost

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} {P U I W : Type} {k m n : ℕ}
    (Q : I → Feed (GraphQuestion (U ⊕ P) 0)) (f : U ⊕ P ≃ Fin k)

noncomputable def shelfReplies (pages : I → ObjectTape n) (base : MarkInput n U)
    (back : Fin n → Option (Fin m)) : I → Channel P m := fun i M =>
  shelfAsk f (pages i) (copyColors base back (fun j x => decide (x ∈ M j)))

noncomputable def shelfMoves [Fintype I] (n : ℕ) (g : BitStore) (u : ShelfFiles Q n g)
    (pos : Fin m → Fin n) :=
  shelfSetup Q f n g u + scatterVisits pos 1

def ShelfBuilt [Fintype I] (G : Facts U Unit Empty W) (p : Fin m → W)
    (r : I → Channel P m) (d : ℕ) :=
  ∃ (n : ℕ) (v : Fin n ≃ W) (g : BitStore) (u : ShelfFiles Q n g),
    let pos := v.symm ∘ p
    let back := copyBack pos
    ShowsGraph g (indexedEdge v G) ∧ ShelfTrace Q f n g u ∧
    (∀ j, SeekPosition pos j (List.finRange m)
      (positionVisits pos j (List.finRange m)) (back j)) ∧
    r = shelfReplies f (shelfPage Q f n g u) (indexedMarks v G) back ∧
    d = shelfMoves Q f n g u pos

theorem shelf_extra (pos : Fin m → Fin n) (h : Injective pos) {ε : ℝ} (u : 0 < ε) :
    (scatterVisits pos 1 : ℝ) ≤ ((n:ℝ)+1)^(2+ε) := by
  have l : m ≤ n := by simpa using Fintype.card_le_of_injective pos h
  have z : scatterVisits pos 1 ≤ (n+1)^2 := by
    apply (scatter_visits pos 1).trans
    rw [one_mul]
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right l 2)) 1).trans
    exact le_of_eq (by ring)
  have j := Nat.cast_le (α := ℝ) |>.mpr z
  push_cast at j
  apply j.trans
  rw [← Real.rpow_natCast]
  push_cast
  exact Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)

theorem shelf_orders (E : Fin n → Fin n → Prop) :
    ∃ g, ShowsGraph g E ∧ Nonempty (ShelfFiles Q n g) := by
  classical
  let g := storeMarks (Equiv.refl (Fin n)) (fun i j => decide (E i j))
  refine ⟨g,?_,⟨fun i => (binderFiles (observedCode n g (Q i).result).1).out⟩⟩
  intro i j
  simp [g,storeMarks,readStore,rowRead]

theorem shelf_mount [Fintype I] (p : I → RealFO L P Empty)
    {K : ∀ X : Type, (X → X → Prop) → Prop} (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m (W : Type) [Finite W] (D : StructureOn L (Fin m))
      (G : Facts U Unit Empty W) (z : Fin m → W), Injective z →
      (∀ i, ReadsThrough D G z (p i) (Q i).result) →
      K _ (G.binary ()) → Simple (G.binary ()) →
      ∃ (d : ℕ) (r : I → Channel P m), ShelfBuilt Q f G z r d ∧
        (d:ℝ) ≤ C*((Nat.card W:ℝ)+1)^(2+ε) ∧
        Responds D p r (C*((Nat.card W:ℝ)+1)^(1+ε)) := by
  obtain ⟨C,c,t⟩ := shelf_program Q f (subgraph_sparse nd) pos
  refine ⟨C+1,by positivity,?_⟩
  intro m W _ D G z inj read mem s
  let n := Nat.card W
  let v := (Finite.equivFin W).symm
  let E := indexedEdge v G
  obtain ⟨g,e,⟨u⟩⟩ := shelf_orders Q E
  have h : SubgraphFamily K _ E := ⟨_,_,v.toEmbedding,mem,fun _ _ a => a⟩
  have j : Simple E := ⟨fun _ => s.1 _,fun _ _ => s.2 _ _⟩
  obtain ⟨tr,setup,run⟩ := t n E h j g e u
  let a := v.symm ∘ z
  refine ⟨_,_,⟨n,v,g,u,e,tr,copy_back a,rfl,rfl⟩,?_,?_⟩
  · rw [shelfMoves,Nat.cast_add,add_mul,one_mul]
    exact add_le_add setup (shelf_extra a (v.symm.injective.comp inj) pos)
  intro i M
  simp only [shelfReplies,copy_colors v G z inj M]
  obtain ⟨ok,cost⟩ := run i (indexedMarks v (markedHost G z M))
  have y := indexed_truth v (markedHost G z M) (Q i).result Fin.elim0
  rw [show v ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → W) from funext fun j => j.elim0] at y
  exact ⟨ok.trans (y.trans ((read i).2 M)),cost.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (by positivity))⟩

end SparseFO
