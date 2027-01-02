module
public import SparseFO.ProfileQuotient
public import SparseFO.Templates
import all SparseFO.Role

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {I : Type} {X : I → Type} [DecidableEq I] {R : Matrix X}
  {k L : ℕ} {s : Finset I} {i : I}

/-- Each position really has its new type. There is no arbitrary choice
of an original object exposed as part of a profile. -/
inductive MixedRole (R : Matrix X) (k L : ℕ) (s : Finset I) (i : I) where
  | original : i ∉ s → X i → MixedRole R k L s i
  | profile : i ∈ s → ProfileSort R i k L → MixedRole R k L s i

def PickList (i : I) : MixedRole R k L s i → Fin k → X i
  | .original _ x => fun _ => x
  | .profile _ u => (profile_total u).choose.val

def PickLists (v : ∀ i, MixedRole R k L s i) : Lists X k :=
  fun i => PickList i (v i)

theorem pick_profile (h : i ∈ s) (u : ProfileSort R i k L) :
    Promote R i (PickList i (.profile h u)) = u.val :=
  congrArg Subtype.val (profile_total u).choose_spec

variable [NeZero k]

theorem pick_valid (v : ∀ i, MixedRole R k L s i) (j : I) :
    Valid L R j (PickLists v j) := by
  unfold PickLists
  cases v j with
  | original _ x => exact constant_valid (NeZero.pos k) _ _ _ x
  | profile _ u => exact (profile_total u).choose.property.2

def PickTuple (v : ∀ i, MixedRole R k L s i) : ∀ i, X i := fun i => PickLists v i 0

def MixedMatrix (R : Matrix X) (k L : ℕ) [NeZero k] (s : Finset I) :
    Matrix (MixedRole R k L s) :=
  fun v => Eval R (PickLists v) s.toList (PickTuple v)

theorem mixed_representatives (big : 2*(L^2+L) < k) (v : ∀ i, MixedRole R k L s i)
    (p : Lists X k) (x : ∀ i, X i) (t : List I) (perm : s.toList.Perm t)
    (lists : ∀ i ∈ s, Valid L R i (p i) ∧ Promote R i (PickLists v i) = Promote R i (p i))
    (fixed : ∀ i ∉ s, PickTuple v i = x i) :
    MixedMatrix R k L s v = Eval R p t x :=
  simultaneous big (nodup_toList _) perm (fun i _ => pick_valid v i)
    (fun i h => (lists i (mem_toList.mp h)).1) (fun i h => (lists i (mem_toList.mp h)).2)
    (fun i h => fixed i (mt mem_toList.mpr h))

theorem mixed_template (s : Finset I) (k : ℕ) [NeZero k] :
    ∃ p : Template I k, ∀ (X : I → Type) (R : Matrix X) (L : ℕ)
      (v : ∀ i, MixedRole R k L s i),
      Interpret R (PickLists v) (PickTuple v) p ↔ MixedMatrix R k L s v := by
  obtain ⟨p,t⟩ := promotion_formula s.toList k
  exact ⟨p,fun _ _ _ _ => t _ _ _ _⟩

def OtherPromotions (s : Finset I) (i : I) := (s.erase i).toList
def MixedTests (i : I) (v : ∀ i, MixedRole R k L s i) : Tests R k L (OtherPromotions s i) :=
  ⟨PickLists v,PickTuple v,fun j _ => pick_valid v j⟩

theorem untouched_entry (h : i ∉ s) (v : ∀ i, MixedRole R k L s i) (w : X i) :
    ObjectRow (MixedMatrix R k L s) i (.original h w) v =
      Stage R k L (OtherPromotions s i) (ObjectRow R i) w (MixedTests i v) := by
  have g (t : List I) (out : i ∉ t) (q : ∀ j, X j) :
      Eval (ObjectRow R i w) (PickLists v) t q =
        Eval R (PickLists v) t (update q i w) := by
    induction t generalizing q with
    | nil => rfl
    | cons j t ih =>
      obtain ⟨ne,f⟩ := not_or.mp (mt List.mem_cons.mpr out)
      unfold Eval Promote
      apply congrArg Vote
      funext a
      unfold Line
      rw [ih f,update_comm (Ne.symm ne)]
  unfold ObjectRow MixedMatrix Stage MixedTests OtherPromotions
  dsimp only
  unfold ObjectRow at g
  rw [erase_eq_of_notMem h,g _ (by simpa using h)]
  apply eval_restrict
  · intro j hj
    have ne : j ≠ i := fun e => h (e ▸ mem_toList.mp hj)
    simp only [PickLists,update_of_ne ne]
  intro j _
  by_cases e : j = i
  · subst j; simp [PickTuple,PickLists,PickList]
  simp only [PickTuple,PickLists,update_of_ne e]

theorem promoted_entry (big : 2*(L^2+L) < k) (h : i ∈ s)
    (v : ∀ i, MixedRole R k L s i) (w : ProfileSort R i k L) :
    ObjectRow (MixedMatrix R k L s) i (.profile h w) v =
      Stage R k L (OtherPromotions s i) (fun u : ProfileSort R i k L => u.val) w (MixedTests i v) := by
  let u := update v i (MixedRole.profile h w)
  let t := OtherPromotions s i
  have nd : t.Nodup := nodup_toList _
  have fresh : i ∉ t := by simp [t,OtherPromotions]
  have perm : s.toList.Perm (i::t) := by
    have e := toList_insert (notMem_erase i s)
    rw [insert_erase h] at e
    exact e
  have val : Promote R i (PickLists u i) = w.val := by
    simp only [PickLists,u,update_self]
    exact pick_profile h w
  change Eval R (PickLists u) s.toList (PickTuple u) = Eval w.val (PickLists v) t (PickTuple v)
  rw [order_independent big (pick_valid u) perm (nodup_toList _),Eval,
    move_first big (pick_valid u) (pick_valid u i) _ nd fresh,val]
  have eq (j : I) (ne : j ≠ i) : PickLists u j = PickLists v j := by
    simp only [PickLists,u,update_of_ne ne]
  have key : Eval w.val (PickLists v) t (PickTuple u) = Eval w.val (PickLists v) t (PickTuple v) := by
    obtain ⟨a,rfl⟩ := profile_total w
    change Eval (Promote R i a.val) _ _ _ = Eval (Promote R i a.val) _ _ _
    rw [← move_first big (pick_valid v) a.property.2 _ nd fresh]
    unfold Promote
    apply congrArg Vote
    funext j
    have same : update (PickTuple u) i (a.val j) = update (PickTuple v) i (a.val j) := by
      funext l
      by_cases e : l = i
      · subst l; simp
      simp only [update_of_ne e,PickTuple,eq _ e]
    simp only [Line,same]
  exact (eval_restrict w.val t (fun j hj => eq j (fun e => fresh (e ▸ hj)))
    (fun _ _ => rfl)).trans key

end
end SparseFO
