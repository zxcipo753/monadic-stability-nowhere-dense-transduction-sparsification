module
public import SparseFO.BookGrowth

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {I A U B W Y : Type} {L : ℕ → Type}

def portValue : Vertex B Y → Option Y
  | .base x | .left _ x | .right _ x => some x
  | .marker => none

theorem port_card [Finite B] [Finite Y] :
    Nat.card (Vertex B Y) ≤ Nat.card (PortLabels B) * (Nat.card Y + 1) := by
  let f : Vertex B Y → PortLabels B × Option Y := fun v => (PortOf v,portValue v)
  have inj : Injective f := by
    intro x y e
    cases x <;> cases y <;> simp_all [f,PortOf,portValue]
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite Y
  let _ := Fintype.ofFinite (Vertex B Y)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_option] using
    Fintype.card_le_of_injective f inj

variable [DecidableEq I] [Finite I] [Finite A] [Finite B] (F : Description L I A U B)

omit [Finite I] [Finite B] in
theorem small_node [Subsingleton W] (D : StructureOn L W) :
    Injective (fun x : QNode F.book D => x.1) := by
  intro x y eq
  obtain ⟨a,u⟩ := code_onto F.book x
  obtain ⟨b,v⟩ := code_onto F.book y
  change x.1 = y.1 at eq
  rw [eq,Subsingleton.elim a b] at u
  exact code_single _ u v

variable [∀ n, Countable (L n)] {K : Structures L}

theorem port_growth (low : SingletonBounds K) {ε : ℝ} (eps : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Type) [Finite W] (D : StructureOn L W),
      (Subsingleton W ∨ (K W D ∧ Interp D (SortCheck F) Empty.elim)) →
      (Nat.card (Vertex B (QNode F.book D)) : ℝ) + 1 ≤ C * (1 + Nat.card W : ℝ)^(1+ε) := by
  obtain ⟨C,nn,b⟩ := book_growth F low eps
  let p : ℝ := Nat.card (PortLabels B)
  have pp : 0 ≤ p := Nat.cast_nonneg _
  refine ⟨p*(C+Nat.card I+1)+1,by positivity,?_⟩
  intro W _ D ok
  let _ := finite_host F D
  let _ : Finite (QNode F.book D) :=
    Finite.of_injective (Vertex.base (B := B)) (fun _ _ e => Vertex.base.inj e)
  let R := (1 + Nat.card W : ℝ)^(1+ε)
  have hi : 1 ≤ R := Real.one_le_rpow (by simp) (by positivity)
  have bound : (Nat.card (QNode F.book D) : ℝ) ≤ (C+Nat.card I)*R := by
    rcases subsingleton_or_nontrivial W with sm|nt
    · have le := Nat.card_le_card_of_injective _ (small_node F D)
      exact (show (Nat.card (QNode F.book D) : ℝ) ≤ Nat.card I by exact_mod_cast le).trans
        ((le_add_of_nonneg_left nn).trans (le_mul_of_one_le_right (by positivity) hi))
    have h := ok.resolve_left (not_subsingleton_iff_nontrivial.mpr nt)
    exact (b _ D h.1 h.2).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (zero_le_one.trans hi))
  have t : (Nat.card (Vertex B (QNode F.book D)) : ℝ) ≤
      p * ((Nat.card (QNode F.book D) : ℝ) + 1) := by
    unfold p
    exact_mod_cast (port_card (B := B) (Y := QNode F.book D))
  change _ ≤ _ * R
  linarith [mul_le_mul_of_nonneg_left (add_le_add bound hi) pp]

end
end SparseFO
