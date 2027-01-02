module
public import SparseFO.CachedEvaluation

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q k l : ℕ} {P : Type}

/-- All the unbounded searches in the instruction indices are
accounted for separately from the vector operations on graph indices. -/
def fitsLookups (b : ℕ) : {l : ℕ} → {P : Type} → ScanRecipe Q l P → Prop
  | _,_,.read _ => True
  | _,_,@ScanRecipe.combine _ _ _ I _ _ src _ =>
    Fintype.card I ≤ b ∧ Fintype.card (I → Bool) ≤ b ∧ ∀ i, fitsLookups b (src i)
  | _,_,.any src => fitsLookups b src
  | _,_,.around d src => d ≤ b ∧ fitsLookups b src
  | l,_,@ScanRecipe.split _ _ _ J _ _ src sub =>
    let k := dropSlots Q l
    k+1 ≤ b ∧ Fintype.card J ≤ b ∧ Fintype.card (Frozen J k Q) ≤ b ∧
    Fintype.card (ReplyBits J k Q) ≤ b ∧ (∀ j, fitsLookups b (src j)) ∧
    ∀ z t, fitsLookups b (sub z t)

theorem fits_lookups (r : ScanRecipe Q l P) {b : ℕ} (h : recipeSize r ≤ b) :
    fitsLookups b r := by
  induction r with
  | read => trivial
  | any _ ih => rw [recipeSize] at h; exact ih (by omega)
  | around _ _ ih => rw [recipeSize] at h; exact ⟨by omega,ih (by omega)⟩
  | @combine l P I _ _ src tab ih =>
    rw [recipeSize] at h
    rw [fitsLookups]
    refine ⟨by omega,by omega,fun i => ih i ?_⟩
    have := single_le_sum (f := fun j => recipeSize (src j))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  | @split l P J _ _ src sub old child =>
    rw [recipeSize] at h
    rw [fitsLookups]
    have le : Fintype.card J ≤ Fintype.card (Frozen J (dropSlots Q l) Q) :=
      Fintype.card_le_of_injective Frozen.old (fun _ _ e => Frozen.old.inj e)
    refine ⟨by omega,by omega,by omega,by omega,fun j => old j ?_,fun z t => child z t ?_⟩
    · have := single_le_sum (f := fun i => recipeSize (src i))
        (fun _ _ => Nat.zero_le _) (mem_univ j)
      omega
    have := single_le_sum (f := fun i => recipeSize (sub z i))
      (fun _ _ => Nat.zero_le _) (mem_univ t)
    have outer := single_le_sum (f := fun i => ∑ x, recipeSize (sub i x))
      (fun _ _ => Nat.zero_le _) (mem_univ z)
    omega

theorem lookup_limits (p : GraphQuestion P k) (fee : ℕ → ℕ) (d : ℕ) :
    let g := emitQuestion p
    let b := callWidth p fee d - 2
    fitsLookups b (g.2 d) ∧ Span g.1 ≤ b ∧ (d+1)*(3*Radius g.1+2) ≤ b := by
  have := span_radius (emitQuestion p).1
  have y := Nat.le_mul_of_pos_left (3*Radius (emitQuestion p).1+2) (show 0 < d+1 by omega)
  dsimp only [callWidth]
  exact ⟨fits_lookups _ (by omega),by omega,by omega⟩

end
end SparseFO
