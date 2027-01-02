module
public import SparseFO.GridReadout
public import SparseFO.RichCells

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {I J X : Type} {O : X → X → Prop} {s : ℕ → Set X} {n : ℕ}

def StripCount (I J : Type) [Fintype I] [Fintype J] :=
  Fintype.card I * (Fintype.card J + 2)

theorem pack_strips (I J : Type) [Fintype I] [Fintype J] (h : StrictLine O)
    (p : OrderedStrips O s n) (room : StripCount I J ≤ n) :
    ∃ (f : I × J → ℕ) (u : I → Bool → X),
      (∀ i, f i < n) ∧ ApartStrips O (s ∘ f) ∧ StripBounds O (s ∘ f) u Prod.fst := by
  let r := Fintype.equivFin I
  let c := Fintype.equivFin J
  let m := Fintype.card J + 2
  let a := fun i => (r i).val * m
  let b := fun i => a i + (Fintype.card J + 1)
  let f := fun ij : I × J => a ij.1 + (c ij.2).val + 1
  have high (i) : b i < n := by
    have z := Nat.mul_le_mul_right m (r i).isLt
    rw [Nat.succ_mul] at z
    change Fintype.card I * m ≤ n at room
    unfold b a
    unfold m at *
    omega
  have inside (i : I × J) : a i.1 < f i ∧ f i < b i.1 := by
    unfold f b
    have := (c i.2).isLt
    omega
  have apart (i j) (e : (r i).val < (r j).val) : b i < a j := by
    have z := Nat.mul_le_mul_right m e
    rw [Nat.succ_mul] at z
    unfold b a
    unfold m at *
    omega
  have order (i j) (ne : i ≠ j) : b i < a j ∨ b j < a i :=
    (lt_or_gt_of_ne (fun e => ne (r.injective (Fin.ext e)))).imp (apart i j) (apart j i)
  have inj : Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ e
    by_cases eq : i = k
    · subst k
      have z : (c j).val = (c l).val := Nat.add_left_cancel (Nat.add_right_cancel e)
      exact Prod.ext rfl (c.injective (Fin.ext z))
    have x := inside (i,j)
    have y := inside (k,l)
    dsimp only at x y
    have := order i k eq
    omega
  have lower (i) : a i < b i := by unfold b; omega
  choose x hx using fun i => p.1 (a i) (lt_trans (lower i) (high i))
  choose y hy using fun i => p.1 (b i) (high i)
  let u := fun i => EndPair (x i) (y i)
  have small (i : I × J) := lt_trans (inside i).2 (high i.1)
  refine ⟨f,u,small,?_,?_⟩
  · intro i j ne
    exact (lt_or_gt_of_ne (show f i ≠ f j from fun e => ne (inj e))).imp
      (fun e => p.2 _ _ e (small j)) (fun e => p.2 _ _ e (small i))
  intro i z hz j
  constructor
  · rintro ⟨l,t⟩
    by_contra ne
    rcases order _ _ ne with e|e
    · have g := p.2 _ _ (lt_trans (inside i).2 e) (lt_trans (lower j) (high j)) z hz _ (hx j)
      exact h.1 z (h.2.1 _ _ _ g l)
    have g := p.2 _ _ (lt_trans e (inside i).1) (small i) _ (hy j) z hz
    exact h.1 z (h.2.1 _ _ _ t g)
  rintro rfl
  exact ⟨p.2 _ _ (inside i).1 (small i) _ (hx _) z hz,
    p.2 _ _ (inside i).2 (high _) z hz _ (hy _)⟩

end
end SparseFO
