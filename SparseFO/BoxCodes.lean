module
public import SparseFO.DegreeGrids

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {n t : ℕ} {P Q : BoxTest}

def OccupiedCells (n : ℕ) (P : BoxTest) :=
  ((range n) ×ˢ (range n)).filter fun z => P z.1 z.1 z.2 z.2

theorem few_cells (n : ℕ) (w : Widens P) (f : AvoidBoxes t P) :
    (OccupiedCells n P).card ≤ n * LinearFactor t := by
  obtain ⟨s,c,h⟩ := linear_pins w f n
  apply le_trans _ c
  apply card_le_card
  rintro ⟨x,y⟩ g
  obtain ⟨e,l⟩ := mem_filter.mp g
  obtain ⟨m,r⟩ := mem_product.mp e
  obtain ⟨z,o,u,v⟩ := h _ y y (mem_range.mp m) le_rfl (mem_range.mp r) l
  exact le_antisymm v u ▸ o

def SameBoard (n : ℕ) (P Q : BoxTest) :=
  ∀ i j, i < n → j < n → (P i i j j ↔ Q i i j j)

theorem same_cells (e : SameBoard n P Q) : OccupiedCells n P = OccupiedCells n Q := by
  apply filter_congr
  rintro ⟨i,j⟩ m
  exact e _ _ (mem_range.mp (mem_product.mp m).1) (mem_range.mp (mem_product.mp m).2)

def CellNumber (s : Pins) (z : ℕ × ℕ) :=
  if h : z ∈ s then (Fintype.equivFin ↥s ⟨z,h⟩).val else 0

theorem cell_number_inj {s : Pins} {z w} (h : z ∈ s) (g : w ∈ s)
    (e : CellNumber s z = CellNumber s w) : z = w := by
  simp only [CellNumber,h,g,↓reduceDIte] at e
  exact congrArg Subtype.val ((Fintype.equivFin ↥s).injective (Fin.ext e))

abbrev CellMask (n t : ℕ) := Fin (n * LinearFactor t) → Fin 2 → Fin 2 → Prop

def PaintChildren (P : BoxTest) (n t : ℕ) : CellMask n t :=
  let s := OccupiedCells n (Batch 2 P)
  fun j a b => ∃ z ∈ s, CellNumber s z = j.val ∧
    P (2*z.1+a.val) (2*z.1+a.val) (2*z.2+b.val) (2*z.2+b.val)

theorem paint_children (w : Widens P) (f : AvoidBoxes t P)
    (h : SameBoard n (Batch 2 P) (Batch 2 Q)) (m : PaintChildren P n t = PaintChildren Q n t)
    (i j : ℕ) (a : i < 2*n) (b : j < 2*n) (e : P i i j j) : Q i i j j := by
  let s := OccupiedCells n (Batch 2 P)
  let z := (i/2,j/2)
  have u : z ∈ s := mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (batch_index (by decide) a),
    mem_range.mpr (batch_index (by decide) b)⟩,w _ _ _ _ _ _ _ _
      (batch_bounds (by decide : 0 < 2) i).1 (batch_bounds (by decide : 0 < 2) i).2
      (batch_bounds (by decide : 0 < 2) j).1 (batch_bounds (by decide : 0 < 2) j).2 e⟩
  have bound : CellNumber s z < n*LinearFactor t := by
    rw [CellNumber,dite_eq_left u]
    apply lt_of_lt_of_le (Fin.isLt _)
    rw [Fintype.card_coe]
    exact few_cells _ (batch_widens w _) (batch_boxes (by decide) f)
  let l : Fin (n * LinearFactor t) := ⟨_,bound⟩
  have c : PaintChildren P n t l ⟨i%2,by omega⟩ ⟨j%2,by omega⟩ :=
    ⟨z,u,rfl,by simpa only [z,Nat.div_add_mod] using e⟩
  rw [m] at c
  unfold PaintChildren at c
  rw [← same_cells h] at c
  obtain ⟨y,g,d,r⟩ := c
  have eq : y = z := cell_number_inj g u d
  simpa only [eq,z,Nat.div_add_mod] using r

def MaskCost (t : ℕ) := 4 * LinearFactor t

theorem masks_card (n t : ℕ) : Fintype.card (CellMask n t) = 2 ^ (n * MaskCost t) := by
  simp only [CellMask,Fintype.card_fun,Fintype.card_fin,Fintype.card_prop,← pow_mul,MaskCost]
  congr 1
  ring

/-- Only occupied parent cells need child masks at the next level. -/
theorem board_codes (t k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (code : BoxTest → I),
      Fintype.card I ≤ 2 ^ (1+(2^k-1)*MaskCost t) ∧
      ∀ P Q, Widens P → Widens Q → AvoidBoxes t P → AvoidBoxes t Q →
        code P = code Q → SameBoard (2^k) P Q := by
  induction k with
  | zero =>
    refine ⟨Prop,inferInstance,fun P => P 0 0 0 0,by simp,?_⟩
    intro P Q _ _ _ _ e i j a b
    rw [show i = 0 by simpa using a,show j = 0 by simpa using b]
    exact Iff.of_eq e
  | succ k ih =>
    obtain ⟨I,fin,c,h,g⟩ := ih
    refine ⟨I × CellMask (2^k) t,inferInstance,
      fun P => (c (Batch 2 P),PaintChildren P (2^k) t),?_,?_⟩
    · rw [Fintype.card_prod,masks_card]
      apply (Nat.mul_le_mul_right _ h).trans
      rw [← pow_add,pow_succ']
      have := Nat.two_pow_pos k
      rw [add_assoc,← add_mul,show 2^k-1+2^k = 2*2^k-1 by omega]
    intro P Q u v p q e
    obtain ⟨r,m⟩ := Prod.mk.inj e
    have a := g _ _ (batch_widens u _) (batch_widens v _)
      (batch_boxes (by decide : 0 < 2) p) (batch_boxes (by decide) q) r
    rw [pow_succ']
    intro i j b d
    exact ⟨paint_children u p a m i j b d,
      paint_children v q (fun _ _ c h => (a _ _ c h).symm) m.symm i j b d⟩

end
end SparseFO
