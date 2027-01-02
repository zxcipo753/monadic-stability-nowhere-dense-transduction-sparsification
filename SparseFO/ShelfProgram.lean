module
public import SparseFO.GraphProgram
public import SparseFO.FeedTrace

@[expose] public section
open Function Finset
namespace SparseFO


variable {P I : Type} {n k : ℕ} (Q : I → Feed (GraphQuestion P 0)) (f : P ≃ Fin k)
abbrev ShelfFiles (n : ℕ) (g : BitStore) := ∀ i, SheetOrder n g (Q i).result

def shelfPage (n : ℕ) (g : BitStore) (u : ShelfFiles Q n g) (i : I) :=
  readyOutput n g f (Q i).result (u i)

noncomputable def shelfAsk (t : ObjectTape n) (b : MarkInput n P) : Bool × ℕ :=
  let r := measuredAnswer (t.map relocate) (storeMarks f b)
  (answerAt r.2 (Fin.elim0 : Fin 0 → Fin n), 1 + 64*readTicks f t b)

noncomputable def shelfSetup [Fintype I] (n : ℕ) (g : BitStore) (u : ShelfFiles Q n g) :=
  ∑ i, ((Q i).ticks + prepareTicks f (Q i).result n g (u i))

def ShelfTrace (n : ℕ) (g : BitStore) (u : ShelfFiles Q n g) :=
  ∀ i,
    let t := shelfPage Q f n g u i
    FeedTrace (Q i) (Q i).ticks (Q i).result ∧
    PreparedTrace f (Q i).result n g (u i) t (prepareTicks f (Q i).result n g (u i)) ∧
    ∀ b, ReadTrace f t b Fin.elim0 (shelfAsk f t b).1 (readTicks f t b)

theorem shelf_margin {d n : ℕ} {a ε : ℝ} (pos : 0 < ε)
    (time : (d:ℝ) ≤ a*((n:ℝ)+1)^(1+ε)) :
    ((1+64*d:ℕ):ℝ) ≤ (1+64*a)*((n:ℝ)+1)^(1+ε) := by
  push_cast
  rw [add_mul,one_mul,mul_assoc]
  exact add_le_add (Real.one_le_rpow (by simp) (by positivity))
    (mul_le_mul_of_nonneg_left time (by positivity))

theorem shelf_program [Fintype I] {K : ∀ X : Type, (X → X → Prop) → Prop}
    (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → Simple E →
      ∀ g, ShowsGraph g E → ∀ u : ShelfFiles Q n g,
      ShelfTrace Q f n g u ∧ (shelfSetup Q f n g u:ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
      ∀ i b, let v := shelfAsk f (shelfPage Q f n g u i) b
             (v.1 = true ↔ Sat (assignment E b) (Q i).result Fin.elim0) ∧
             (v.2:ℝ) ≤ C*((n:ℝ)+1)^(1+ε) := by
  choose c h t using fun i => graph_program f (Q i).result (by decide) K nd ε pos
  let a := fun i => ((Q i).ticks:ℝ)+c i
  let b := fun i => 1+64*c i
  have y (i) : 0 ≤ a i := add_nonneg (by positivity) (h i)
  have z (i) : 0 ≤ b i := by unfold b; have := h i; positivity
  have A := sum_nonneg (s := univ) (fun i _ => y i)
  have B := sum_nonneg (s := univ) (fun i _ => z i)
  refine ⟨(∑ i, a i)+(∑ i, b i),add_nonneg A B,?_⟩
  intro n E m s g e u
  have r (i) := t i n E m s g e (u i)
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
  have le := (single_le_sum (f := b) (fun j _ => z j) (mem_univ i)).trans (le_add_of_nonneg_left A)
  exact ⟨(ok Fin.elim0).2,(shelf_margin pos cost).trans (mul_le_mul_of_nonneg_right le (by positivity))⟩

end SparseFO
