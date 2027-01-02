module
public import SparseFO.MatrixBounds
public import Mathlib.Tactic.FinCases

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO

variable {A B C : Type} {d : ℕ}

def MixedLaw (F : A → B → C → Prop)
    (x : (Fin d → Prop) → A) (y : Fin d → B) (z : Fin d → C) :=
  ∀ u v i j k l, i ≠ j → k ≠ l → (i < j ↔ k < l) → (u i ↔ v k) → (u j ↔ v l) →
    (F (x u) (y i) (z j) ↔ F (x v) (y k) (z l))

theorem mixed_reverse {F : A → B → C → Prop} {x : (Fin d → Prop) → A}
    {y : Fin d → B} {z : Fin d → C} (h : MixedLaw F x y z) :
    MixedLaw (fun a c b => F a b c) x z y := by
  intro u v i j k l ij kl s a b
  exact h u v j i l k ij.symm kl.symm (by omega) b a

theorem force_constant {F : A → B → C → Prop} {x : (Fin (d+2) → Prop) → A}
    {y : Fin (d+2) → B} {z : Fin (d+2) → C} (h : MixedLaw F x y z)
    (low : ∀ c, ¬ Shreds (fun a b => F a b c) d)
    (u v : Fin (d+2) → Prop) (i j : Fin (d+2)) (ij : i ≠ j) (e : u j ↔ v j) :
    F (x u) (y i) (z j) ↔ F (x v) (y i) (z j) := by
  have step (r s : Fin (d+2) → Prop) (eq : r j ↔ s j)
      (yes : F (x r) (y i) (z j)) (no : ¬ F (x s) (y i) (z j)) : False := by
    let f := fun a : Fin d => a.succ.castSucc
    let b : Fin (d+2) := if i < j then Fin.last (d+1) else 0
    have lt (a) : f a ≠ b ∧ (f a < b ↔ i < j) := by
      unfold f b
      split <;> simp only [Ne,Fin.ext_iff,Fin.lt_def,Fin.val_castSucc,Fin.val_succ,
        Fin.val_last,Fin.val_zero] <;> omega
    let w := fun (t : Fin d → Prop) (k : Fin (d+2)) =>
      if k = b then r j else ∃ a, f a = k ∧ (if t a then r i else s i)
    have mid (t a) : w t (f a) ↔ (if t a then r i else s i) := by
      simp only [w,ite_eq_right (lt a).1]
      exact ⟨fun ⟨k,p,q⟩ => (show k = a by exact Fin.ext (Nat.succ.inj (congrArg (@Fin.val (d+2)) p))) ▸ q,
        fun p => ⟨a,rfl,p⟩⟩
    have endbit (t) : w t b ↔ r j := by simp [w]
    apply low (z b)
    refine ⟨x ∘ w,y ∘ f,fun t a => ?_⟩
    by_cases g : t a
    · exact iff_of_true ((h _ r _ _ i j (lt a).1 ij (lt a).2
        (by simpa only [ite_eq_left g] using mid t a) (endbit t)).mpr yes) g
    exact iff_of_false (fun p => no ((h _ s _ _ i j (lt a).1 ij (lt a).2
      (by simpa only [ite_eq_right g] using mid t a) ((endbit t).trans eq)).mp p)) g
  exact ⟨fun p => Classical.byContradiction fun q => step u v e p q,
    fun p => Classical.byContradiction fun q => step v u e.symm p q⟩

def CompareRow (F : A → B → C → Prop) (b : A) (S : Finset C) (a : A) (y : B) :=
  ∃ c ∈ S, F a y c ∧ ¬ F b y c

theorem diagonal_matrix {F : A → B → C → Prop} {x : (Fin (d+2) → Prop) → A}
    {y : Fin (d+2) → B} {z : Fin (d+2) → C} (h : MixedLaw F x y z)
    (col : ∀ c, ¬ Shreds (fun a b => F a b c) d)
    (row : ∀ b, ¬ Shreds (fun a c => F a b c) d)
    (diag : ∀ u i, F (x u) (y i) (z i) ↔ u i) :
    Shreds (CompareRow F (x fun _ => False) (univ.image z)) (d+2) := by
  let o := fun _ : Fin (d+2) => False
  refine ⟨x,y,fun u i => ?_⟩
  constructor
  · rintro ⟨c,mem,p,q⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    by_cases e : i = j
    · subst j
      exact (diag u i).mp p
    let v := fun k => k = j ∧ u k
    have a := force_constant h col u v i j e (by simp [v])
    have b := force_constant (mixed_reverse h) row v o j i (Ne.symm e) (by simp [v,o,e])
    exact (q (b.mp (a.mp p))).elim
  intro p
  exact ⟨z i,mem_image_of_mem _ (mem_univ i),(diag u i).mpr p,(diag o i).mp⟩

theorem rich_mixed (d : ℕ) :
    ∃ D : Pattern, ∀ (A B C : Type) (F : A → B → C → Prop)
    (a : Fin D.l → A) (b : Fin D.r → B) (c : Fin D.r → C),
    (∀ i j, F (a i) (b j) (c j) ↔ D.bit i j = true) →
    ∃ (x : (Fin d → Prop) → A) (y : Fin d → B) (z : Fin d → C), MixedLaw F x y z ∧
      ∀ u i, F (x u) (y i) (z i) ↔ u i := by
  let _ := LinearOrder.lift' _ (Fintype.equivFin (Fin d → Prop)).injective
  obtain ⟨D,s⟩ := thin_entries (fun (i : Fin d → Prop) => i) 1 2 (Prop × Prop)
  refine ⟨D,fun A B C F a b c e => ?_⟩
  obtain ⟨l,r,_,_,hit,t⟩ := s (fun u v =>
    (F (a (u 0)) (b (v 0)) (c (v 1)),F (a (u 0)) (b (v 1)) (c (v 0))))
  refine ⟨a ∘ l,b ∘ r,c ∘ r,?_,fun u i => (e _ _).trans (hit _ _)⟩
  have pairs (u v : Fin d → Prop) (i j k m : Fin d) (ij : i < j) (km : k < m)
      (p : u i ↔ v k) (q : u j ↔ v m) :=
    t (fun _ => u) ![i,j] (fun _ => v) ![k,m] (fun {a b} lt => (lt.ne (Subsingleton.elim a b)).elim)
      (by intro x y lt; fin_cases x <;> fin_cases y <;> first | exact ij | exfalso; revert lt; decide)
      (fun {a b} lt => (lt.ne (Subsingleton.elim a b)).elim)
      (by intro x y lt; fin_cases x <;> fin_cases y <;> first | exact km | exfalso; revert lt; decide)
      (by intro _ z; fin_cases z; exact p; exact q)
  intro u v i j k m ij km g p q
  rcases lt_or_gt_of_ne ij with h|h
  · exact iff_of_eq (congrArg Prod.fst (pairs u v i j k m h (g.mp h) p q))
  exact iff_of_eq (congrArg Prod.snd (pairs u v j i m k h (by omega) q p))

end SparseFO
