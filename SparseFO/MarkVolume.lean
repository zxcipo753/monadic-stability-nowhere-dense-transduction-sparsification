module
public import SparseFO.MarkReturn

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {Q k m n : ℕ}

theorem branch_sum {r c : ℕ} {v w b : I → ℕ} (pos : ∀ i, 0 < v i)
    (bounds : ∀ i, b i ≤ c*(w i+1)) :
    ∑ i, (r*(v i+1)+b i) ≤ (2*r+c)*(∑ i, (v i+w i)) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have t := Nat.mul_le_mul_left r (show v i+1 ≤ 2*(v i+w i) by have := pos i; omega)
  have u := (bounds i).trans (Nat.mul_le_mul_left c (show w i+1 ≤ v i+w i by have := pos i; omega))
  rw [add_mul,mul_assoc,Nat.mul_left_comm 2]
  exact Nat.add_le_add t u

def forkRate (J : Type) [Fintype J] (k Q : ℕ) (d : J → ℕ) (c : ℕ) :=
  ((∑ j, d j)+2)+(2*joinRate J k Q+c)

theorem fork_sum {r c : ℕ} {v w b : I → ℕ} {a d : J → ℕ}
    (pos : ∀ i, 0 < v i) (bounds : ∀ i, b i ≤ c*(w i+1))
    (eq : n = m+∑ i, (v i+w i)) (prev : ∀ j, a j ≤ d j*(n+1)) :
    (∑ j, a j) + 2*(m+1) + ∑ i, (r*(v i+1)+b i) ≤
    ((∑ j, d j)+2+(2*r+c))*(n+1) := by
  rw [add_mul,add_mul,sum_mul]
  exact Nat.add_le_add (Nat.add_le_add (sum_le_sum (fun j _ => prev j))
    (Nat.mul_le_mul_left _ (by omega))) ((branch_sum pos bounds).trans
      (Nat.mul_le_mul_left _ (by omega)))

variable {P : Type} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}

theorem split_work (A : Layout E (Radius Q) S)
    (V : BlockId A → ℕ → ℕ) (D : BlockId A → BlockData n k)
    (part : ∀ j, (D j).cluster = ClusterPiece A j)
    (route : Fin n → BlockId A) (which : Fin n → Option (Fin k))
    {d : J → ℕ} {c : ℕ}
    (src : J → MarkProgram n Q P)
    (sub : BlockId A → ChildPrograms n Q k J)
    (old : ∀ j, arrayWork (src j) S.card ≤ d j*(LevelVolume A V 0+1))
    (cost : ∀ j, bankWork (sub j) (D j).child.card ≤ c*(V j 0+1)) :
    arrayWork (.split D route which src sub) S.card ≤
      forkRate J k Q d c * (LevelVolume A V 0+1) := by
  have e : LevelVolume A V 0 = S.card+∑ i, ((D i).cluster.card+V i 0) := by
    simp [LevelVolume,part]
  have pos (i) : 0 < (D i).cluster.card := by
    rw [part]
    obtain ⟨y,m,_⟩ := piece_center A i
    exact card_pos.mpr ⟨y,m⟩
  rw [arrayWork]
  exact fork_sum pos cost e old

theorem empty_scan (Q : ℕ) (P : Type) :
    ∃ p : MarkProgram n Q P, FitsRows p ∅ true ∧ arrayWork p 0 ≤ 1 :=
  ⟨.combine (I := Empty) Empty.elim (fun _ => false),.combine _ (fun i => i.elim),by simp [arrayWork]⟩

end
end SparseFO
