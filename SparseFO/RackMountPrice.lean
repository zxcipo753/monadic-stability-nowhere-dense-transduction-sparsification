module
public import SparseFO.RackGraphMeter

@[expose] public section
open Function Finset
namespace SparseFO

variable (b : ℕ → ℕ) (d : ℕ) {L : ℕ → Type} {U P I : Type} {k : ℕ}
    (F : I → Feed (GraphQuestion (U ⊕ P) 0)) (h : U ⊕ P ≃ Fin k)

variable [PagePlan]

theorem mount_quote [Fintype I] (p : I → RealFO L P Empty)
    : ∀ m n (W : Type) (v : Fin n ≃ W) (D : StructureOn L (Fin m))
      (G : Facts U Unit Empty W) (z : Fin m → W), Injective z →
      (∀ i, ReadsThrough D G z (p i) (F i).result) →
      BudgetGraph b (G.binary ()) → Simple (G.binary ()) →
      ShelfTrace F h n (mountBits v G) (mountOrders v G F) ∧
      (mountTime v G z F h:ℝ) ≤ (shelfQuote b d F k+1:ℝ)*((n:ℝ)+1)^(2+tolerance d) ∧
      Responds D p (mountBank v G z F h) ((shelfQuote b d F k+1:ℝ)*((n:ℝ)+1)^(1+tolerance d)) := by
  have pos := (tolerance_range d).1
  intro m n W v D G z inj read mem s
  let E := indexedEdge v G
  have a : BudgetGraph b E := budget_subgraph b mem v v.injective (fun _ _ x => x)
  have j : Simple E := ⟨fun _ => s.1 _,fun _ _ => s.2 _ _⟩
  obtain ⟨tr,setup,run⟩ := shelf_quote b d F h a j (mount_bits v G) (mountOrders v G F)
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

variable (Q : ℕ → GraphQuestion P 0) (f : P ≃ Fin k) (work : ℕ → ℕ)

def clockPrice (k i : ℕ) := i+2+work i + graphQuote b k (Q i) d + graphQuote b k (Q i) d

omit [PagePlan] in
theorem clock_price (i : ℕ) {n : ℕ} {E : Fin n → Fin n → Prop} {g : BitStore}
    (mem : BudgetGraph b E) (s : Simple E) (e : ShowsGraph g E) (a : MarkInput n P)
    (u : GuardOrder Q n g) :
    GuardEvidence Q f n g a u i ∧
    (guardBit Q f n g a u i = true ↔ Sat (assignment E a) (Q i) Fin.elim0) ∧
    (i+2+(guardCharge Q f work n g a u i:ℝ)) ≤ clockPrice b d Q work k i*((n:ℝ)+1)^(2+tolerance d) := by
  let p := Q i
  let j := work i
  let C : ℝ := graphQuote b k p d
  have c : 0 ≤ C := by unfold C; positivity
  have pos := (tolerance_range d).1
  obtain ⟨pr,time,q⟩ := graph_meter b d f p (by decide) mem s e (u i)
  obtain ⟨r,yes⟩ := (q a).2 Fin.elim0
  refine ⟨⟨pr,r⟩,yes,?_⟩
  rw [show (clockPrice b d Q work k i:ℝ) = (i:ℝ)+2+j+C+C by
    simp only [clockPrice,Nat.cast_add,Nat.cast_ofNat]; rfl]
  have o : 1 ≤ (n:ℝ)+1 := by simp
  have le := (q a).1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    o (by linarith : (1:ℝ)+tolerance d ≤ 2+tolerance d)) c)
  have jt := le_mul_of_one_le_right (show 0 ≤ (i:ℝ)+2+j by positivity)
    (Real.one_le_rpow o (by positivity : 0 ≤ (2:ℝ)+tolerance d))
  rw [add_mul,add_mul _ C]
  apply le_trans _ (add_le_add (add_le_add jt time) le)
  simp only [guardCharge,p,j,Nat.cast_add]
  exact le_of_eq (by ring)

end SparseFO
