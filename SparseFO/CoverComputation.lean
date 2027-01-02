module
public import SparseFO.ComputedBlocks

@[expose] public section
open Function Finset
namespace SparseFO
variable {n : ℕ} {G : Fin n → Fin n → Prop} {A : AdjLists n}

def coveredBits (A : AdjLists n) (r : ℕ) :=
  let p := ballBits A r
  fun (l : List (Fin n)) y => l.any fun x => p x y

theorem covered_bits_exact (h : ListsFor G A) (r : ℕ) (l : List (Fin n)) (z : Fin n) :
    coveredBits A r l z = true ↔ Enlarged G r l z := by
  simp only [coveredBits,List.any_eq_true,Enlarged]
  exact exists_congr fun x => and_congr_right fun _ => iff_of_eq (congrFun (congrFun (ball_bits h r) x) z)

theorem cover_computation {K : ∀ X : Type, (X → X → Prop) → Prop}
    (nd : NowhereDense K) (r : ℕ) {ε : ℝ} (eps : 0 < ε) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ n (G : Fin n → Fin n → Prop) (A : AdjLists n),
      SubgraphFamily K _ G → Simple G → ListsFor G A →
      let B := coverLists A r
      ((tableAccess A r : ℝ) + tableAccess A (2*r) + tableAccess A (3*r) ≤
        C*((n:ℝ)+1)^(2+ε)) ∧
      B.flatten.Nodup ∧ (∀ x, x ∈ B.flatten) ∧
      (∀ x, ∃ a ∈ B, ∀ y, ClosedBall G r x y → coveredBits A r a y = true) ∧
      (∀ a ∈ B, ∃ v ∈ a, ∀ y, coveredBits A r a y = true → ClosedBall G (3*r) v y) ∧
      ∀ y, (BlockLoadAt G r B y : ℝ) ≤ D*((n:ℝ)+1)^ε := by
  obtain ⟨C,u,t⟩ := distance_access nd r eps
  obtain ⟨E,v,w⟩ := distance_access nd (2*r) eps
  obtain ⟨F,y,z⟩ := distance_access nd (3*r) eps
  obtain ⟨D,l,b⟩ := ball_cover nd r eps
  refine ⟨C+E+F,D,by positivity,l,?_⟩
  intro n G A mem s h
  obtain ⟨g,d⟩ := computed_line h r
  obtain ⟨⟨ndp,all⟩,cover,rad,load⟩ := (b _ _ mem s).2 _ _ g d
  let _ : DecidableEq (Fin n) := fun i j => Classical.propDecidable (i = j)
  refine ⟨?_,ndp,fun x => List.mem_toFinset.mp (by rw [all]; exact mem_univ _),?_,?_,?_⟩
  · rw [add_mul,add_mul]
    exact add_le_add (add_le_add (t n G A mem s h).2 (w n G A mem s h).2) (z n G A mem s h).2
  · simpa only [covered_bits_exact h] using cover
  · simpa only [covered_bits_exact h] using rad
  simpa only [Fintype.card_fin] using load

end SparseFO
