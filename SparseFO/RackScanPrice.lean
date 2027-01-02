module
public import SparseFO.RackNodePrice

@[expose] public section
open Function Finset
namespace SparseFO

variable {n l Q : ℕ} {P : Type} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}

/-- Arithmetic on the recipe alone. Count every reply branch of
every child, even if a particular question never uses that branch. -/
def scanQuote {Q : ℕ} : {l : ℕ} → {P : Type} → ScanRecipe Q l P → ℕ
  | _,_,.read _ => 1
  | _,_,@ScanRecipe.combine _ _ _ I _ _ src _ =>
    Fintype.card I + Fintype.card (I → Bool) + ∑ i, scanQuote (src i)
  | _,_,.any r => 2 + scanQuote r
  | _,_,.around _ r => 3 + scanQuote r
  | l,_,@ScanRecipe.split _ _ _ J _ _ src sub =>
    let k := dropSlots Q l
    let _ : DecidableEq (Frozen J k Q) := sameFrozen
    forkRate J k Q (fun j => scanQuote (src j)) (∑ z, ∑ r, scanQuote (sub z r)) + 1

open scoped Classical in
theorem split_quote {J : Type} [Fintype J] [DecidableEq J] (src : J → ScanRecipe Q l P)
    (sub : ReplyRecipes Q (l+1) (dropSlots Q l) J) :
    scanQuote (.split src sub) = forkRate J (dropSlots Q l) Q (fun j => scanQuote (src j))
      (∑ z, ∑ r, scanQuote (sub z r)) + 1 := by
  rw [scanQuote]
  congr 2

theorem price_sum {I : Type} {a b : Fintype I} {f g : I → ℕ}
    (h : ∀ i, f i ≤ g i) :
    (∑ i ∈ @Finset.univ I a, f i) ≤ ∑ i ∈ @Finset.univ I b, g i := by
  rw [Subsingleton.elim a b]
  exact sum_le_sum fun i _ => h i

theorem price_card {I : Type} {a b : Fintype I} {x y z : ℕ} (h : y ≤ z) :
    (x + @Fintype.card I a)*y ≤ (x + @Fintype.card I b)*z := by
  rw [Subsingleton.elim a b]
  exact Nat.mul_le_mul_left _ h

open scoped Classical in
theorem scan_quote (s : Simple E) (a : ScanRecipe Q l P)
    (H : PrefixRun E (3*Radius Q) l S) {W : ℕ → ℕ} (t : RankedTree s (Radius Q) H W) :
    arrayWork (buildScan s a H) S.card ≤ scanQuote a * (W 0+1) := by
  have size {l S} {H : PrefixRun E (3*Radius Q) l S} {W : ℕ → ℕ}
      (h : RankedTree s (Radius Q) H W) : S.card+1 ≤ W 0+1 := by
    cases h with
    | empty => simp
    | fork => simp [LevelVolume]
  induction a generalizing S W with
  | read =>
    rw [buildScan,arrayWork,scanQuote,one_mul]
    exact size t
  | combine src tab ih =>
    rw [buildScan,arrayWork,scanQuote,add_mul _ _ (W 0+1),sum_mul]
    exact Nat.add_le_add (price_card (size t)) (sum_le_sum fun i _ => ih i H t)
  | any a ih | around _ a ih =>
    rw [buildScan,arrayWork,scanQuote,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (size t)) (ih H t)
  | @split l P J fi de src sub old child =>
    rw [split_quote]
    cases t with
    | empty =>
      rw [buildScan,dite_eq_right Finset.not_nonempty_empty,card_empty]
      exact (vacant_rows n Q P).2.trans (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    | fork H m A p order pick V kids =>
      subst p A
      rw [buildScan,dite_eq_left m]
      simp only [rank_block]
      apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
      apply split_work _ _ _ (fun _ => rfl) _ _ _ _ (fun j => old j H
        (.fork H m _ _ rfl rfl V kids))
      intro i
      rw [bankWork,sum_mul]
      apply sum_le_sum
      intro z _
      rw [sum_mul]
      exact price_sum fun r => child z r _ (kids i)

end SparseFO
