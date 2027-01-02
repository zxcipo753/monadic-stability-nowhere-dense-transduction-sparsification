module
public import SparseFO.ResidualLabels

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X C : Type} {d b r k : ℕ}

def FinalBit (R : X → X → Prop) (I J : Fin r → IncTest X k) (x y : X) := Rounds R I J x y r

abbrev BoundLabels (X : Type) (r k : ℕ) := (Fin r × (Fin k × X)) ⊕ (X → Prop)

variable [Finite X] (R : X → X → Prop) (I J : Fin r → IncTest X k)

def RowLabels (x : X) := Collected (fun i => AllLabels (I i) x) {FinalBit R I J x}
def ColumnLabels (y : X) := Collected (fun i => AllLabels (J i) y) (Residue (FinalBit R I J) y)

theorem equal_labels [DecidableEq (BoundLabels X r k)] (x u y v : X)
    (eq : RowLabels R I J x ∩ ColumnLabels R I J y =
          RowLabels R I J u ∩ ColumnLabels R I J v) : R x y ↔ R u v := by
  have e (z) := Iff.of_eq (congrArg (fun s => z ∈ s) eq)
  have hits (t) : Predicts (I t) (J t) x y ↔ Predicts (I t) (J t) u v := by
    refine exists_congr fun z => ?_
    simpa only [mem_inter,RowLabels,ColumnLabels,collected_tag,all_labels] using e (.inl (t,z))
  have final (a b) : FinalBit R I J a b ↔
      ∃ z, Sum.inr z ∈ RowLabels R I J a ∩ ColumnLabels R I J b := by
    simp [RowLabels,ColumnLabels,Collected,residue_test]
  exact rounds_back I J hits r ((final x y).trans ((exists_congr fun z =>
    e (.inr z)).trans (final u v).symm))

def MarkedIncidence (col : WordTwins d → C) (b : ℕ) (I : IncTest (WordTwins d) k) :=
  RespectsTwins col I ∧ ¬ RectangleOf I b

def RemovalCost (r k b : ℕ) := r * (k*b+b) + 1

theorem removal_bound [Fintype C] (col : WordTwins d → C) (many : Fintype.card C * b < d)
    (pos : 0 < b) (A B : Fin r → IncTest (WordTwins d) k)
    (left : ∀ i, MarkedIncidence col b (A i)) (right : ∀ i, MarkedIncidence col b (B i))
    (low : ¬ Ladder (FinalBit TwinEdge A B) 2) :
    (d : ℝ) ≤ 2*(2+Real.sqrt 2)^(RemovalCost r k b) := by
  obtain ⟨s,h⟩ := twin_sample col many
  let a : Fin b := ⟨0,pos⟩
  let u := fun x => s x a
  have ok (D : IncTest (WordTwins d) k) (g : MarkedIncidence col b D) (x) :
      (AllLabels D (u x)).card ≤ k*b+b :=
    sampled_degree g.1 g.2 (s x) (h x).1 (fun i j =>
      ((h x).2.1 i).trans ((h x).2.1 j).symm) (h x).2.2 a
  apply word_density (m := RemovalCost r k b) (fun x => RowLabels TwinEdge A B (u x))
    (fun y => ColumnLabels TwinEdge A B (u y))
  · intro x z y v eq
    let _ : DecidableEq (BoundLabels (WordTwins d) r k) := fun a b => Classical.propDecidable (a = b)
    have t := equal_labels TwinEdge A B (u x) (u z) (u y) (u v) eq
    simpa only [TwinEdge,u,fun w => (h w).2.1 a] using t
  · intro x
    exact collected_card (fun i => ok _ (left i) x) (by simp)
  intro y
  exact collected_card (fun i => ok _ (right i) y) (residue_small low _)

end
end SparseFO
