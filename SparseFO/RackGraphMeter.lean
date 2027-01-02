module
public import SparseFO.RackChildBounds

@[expose] public section
open Function Finset
namespace SparseFO

variable (b : ℕ → ℕ) (d : ℕ) {P : Type} {n k m : ℕ} {E : Fin n → Fin n → Prop} {g : BitStore}

def graphDomain (b : ℕ → ℕ) := fun (X : Type) (E : X → X → Prop) => BudgetGraph b E

theorem graph_domain_sparse : NowhereDense (graphDomain b) :=
  fun r => ⟨b r,fun _ _ g => g r⟩

theorem graph_meter (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1)
    (h : BudgetGraph b E) (s : Simple E) (e : ShowsGraph g E) (a : SheetOrder n g p) :
    let t := readyOutput n g f p a
    let z := prepareTicks f p n g a
    PreparedTrace f p n g a t z ∧ (z:ℝ) ≤ graphQuote b m p d*((n:ℝ)+1)^(2+tolerance d) ∧
    ∀ u, (readTicks f t u:ℝ) ≤ graphQuote b m p d*((n:ℝ)+1)^(1+tolerance d) ∧ ∀ i,
      let v := answerAt (measuredAnswer (t.map relocate) (storeMarks f u)).2 i
      ReadTrace f t u i v (readTicks f t u) ∧ (v = true ↔ Sat (assignment E u) p i) := by
  obtain ⟨_,_,t⟩ := graph_program f p small _ (graph_domain_sparse b) _ (tolerance_range d).1
  obtain ⟨q,_,r⟩ := t n E h s g e a
  obtain ⟨i,j⟩ := graph_quote b d f p small s h e a
  exact ⟨q,i,fun u => ⟨j u,(r u).2⟩⟩

variable {I : Type} [Fintype I] (Q : I → Feed (GraphQuestion P 0)) (f : P ≃ Fin m)

def shelfQuote (m : ℕ) :=
  (∑ i, ((Q i).ticks + graphQuote b m (Q i).result d)) +
    ∑ i, (1 + 64*graphQuote b m (Q i).result d)

theorem shelf_quote (mem : BudgetGraph b E) (s : Simple E) (e : ShowsGraph g E)
    (u : ShelfFiles Q n g) :
    ShelfTrace Q f n g u ∧ (shelfSetup Q f n g u:ℝ) ≤ shelfQuote b d Q m*((n:ℝ)+1)^(2+tolerance d) ∧
    ∀ i a, let v := shelfAsk f (shelfPage Q f n g u i) a
           (v.1 = true ↔ Sat (assignment E a) (Q i).result Fin.elim0) ∧
           (v.2:ℝ) ≤ shelfQuote b d Q m*((n:ℝ)+1)^(1+tolerance d) := by
  let c := fun i => (graphQuote b m (Q i).result d:ℝ)
  let a := fun i => ((Q i).ticks:ℝ)+c i
  let z := fun i => 1+64*c i
  have pos := (tolerance_range d).1
  have y (i) : 0 ≤ a i := by unfold a c; positivity
  have w (i) : 0 ≤ z i := by unfold z c; positivity
  have A := sum_nonneg (s := univ) (fun i _ => y i)
  have B := sum_nonneg (s := univ) (fun i _ => w i)
  have r (i) := graph_meter b d f (Q i).result (by decide) mem s e (u i)
  have eq : (shelfQuote b d Q m:ℝ) = (∑ i, a i) + ∑ i, z i := by
    simp only [shelfQuote,Nat.cast_add,Nat.cast_sum,Nat.cast_one,Nat.cast_ofNat,Nat.cast_mul]; rfl
  rw [eq]
  refine ⟨fun i => ⟨feed_trace _,(r i).1,fun j => ((r i).2.2 j).2 Fin.elim0 |>.1⟩,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right B) (by positivity))
    rw [shelfSetup,Nat.cast_sum,sum_mul]
    apply sum_le_sum
    intro i _
    unfold a
    rw [Nat.cast_add,add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (by simp) (by positivity))) (r i).2.1
  intro i j
  obtain ⟨cost,ok⟩ := (r i).2.2 j
  have le := (single_le_sum (f := z) (fun i _ => w i) (mem_univ i)).trans (le_add_of_nonneg_left A)
  exact ⟨(ok Fin.elim0).2,(shelf_margin pos cost).trans (mul_le_mul_of_nonneg_right le (by positivity))⟩

end SparseFO
