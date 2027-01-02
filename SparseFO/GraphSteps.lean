module
public import SparseFO.GraphChain

@[expose] public section
open Function Finset
namespace SparseFO


variable {P : Type} {m n k : ℕ} (g : BitStore) (f : P ≃ Fin m) (p : GraphQuestion P k)

theorem chain_capacity {u r : ℕ} (n b : ℕ) (v : u ≤ r+2) (l : 1 ≤ r) :
    u ≤ 32*r*BinaryLength (5*r+n+1)+b := by
  have h : 0 < BinaryLength (5*r+n+1) := by unfold BinaryLength; omega
  have := Nat.le_mul_of_pos_right (32*r) h
  omega

theorem graph_steps (n : ℕ) (o : SheetChoices p) :
    let a := o (visitHeight n g p).out
    ∃ t, ReachesOutput (chainStep g f p o) (.measure (visitHeight n g p)) t (readyOutput n g f p a) ∧
      t ≤ prepareTicks f p n g a := by
  intro a
  obtain ⟨t,r,b⟩ := carry_measure g f p o (visitHeight n g p)
  refine ⟨t,r,?_⟩
  have v : t ≤ pressCells n g f p a + 2 := by
    let j := graphStart n g p a
    change t ≤ (visitHeight n g p).cost+j.action.cost+(assemblyMoves j.action.out+1)+2 at b
    unfold pressCells
    change t ≤ (visitHeight n g p).cost+j.syntaxWork+j.action.cost+
      (assemblyMoves j.action.out+1+_)+2
    omega
  have l : 1 ≤ pressCells n g f p a := by unfold pressCells; dsimp only; omega
  exact chain_capacity n (installTape m (readyOutput n g f p a)) v l

theorem graph_machine (small : k ≤ 1) (K : ∀ X : Type, (X → X → Prop) → Prop)
    (nd : NowhereDense K) (ε : ℝ) (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → Simple E →
      ∀ g, ShowsGraph g E → ∀ o : SheetChoices p,
      let a := o (visitHeight n g p).out
      let d := prepareTicks f p n g a
      let t := readyOutput n g f p a
      PreparedTrace f p n g a t d ∧ (d:ℝ) ≤ C*((n:ℝ)+1)^(2+ε) ∧
      (∃ j, ReachesOutput (chainStep g f p o) (.measure (visitHeight n g p)) j t ∧ j ≤ d) ∧
      ∀ b, (readTicks f t b:ℝ) ≤ C*((n:ℝ)+1)^(1+ε) ∧ ∀ u,
        let v := answerAt (measuredAnswer (t.map relocate) (storeMarks f b)).2 u
        ReadTrace f t b u v (readTicks f t b) ∧ (v = true ↔ Sat (assignment E b) p u) := by
  obtain ⟨C,c,j⟩ := graph_program f p small K nd ε pos
  refine ⟨C,c,?_⟩
  intro n E h s g e o a d t
  obtain ⟨tr,b,read⟩ := j n E h s g e a
  exact ⟨tr,b,graph_steps g f p n o,read⟩

end SparseFO
