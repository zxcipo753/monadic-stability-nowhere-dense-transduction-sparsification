module
public import SparseFO.GuardAssembly
import all SparseFO.Role

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {I X Y : Type} [Finite I] [DecidableEq I]

def EquivalentTest {J : Type} (p q : Bare L J) : Bare L J :=
  .conj (.neg (.conj p (.neg q))) (.neg (.conj q (.neg p)))

theorem equivalent_test {J : Type} (D : StructureOn L X) (p q : Bare L J) (v : J → X) :
    Interp D (EquivalentTest p q) v ↔ (Interp D p v ↔ Interp D q v) := by
  simp only [Interp,EquivalentTest,RealSat]
  tauto

def SubstituteRole (R : Bare L I) (i : I) (k : TwoRoles) : Bare L (I ⊕ TwoRoles) :=
  .subst id (update Sum.inl i (Sum.inr k)) R

def EqualRows (R : Bare L I) (i : I) : Bare L TwoRoles :=
  .neg (.ex (.neg (EquivalentTest (SubstituteRole R i (.inl ()))
    (SubstituteRole R i (.inr ())))))

omit [Finite I] in
theorem substitute_role (D : StructureOn L X) (R : Bare L I) (i : I)
    (k : TwoRoles) (v : I → X) (a : TwoRoles → X) :
    Interp D (SubstituteRole R i k) (Sum.elim v a) ↔ Interp D R (update v i (a k)) := by
  have e : Sum.elim v a ∘ update Sum.inl i (Sum.inr k) = update v i (a k) := by
    funext j
    by_cases t : j = i
    · subst j; simp
    simp [update_of_ne t]
  simp only [SubstituteRole,Interp,RealSat,comp_id,e]

theorem equal_rows (D : StructureOn L X) (R : Bare L I) (i : I) (x y : X) :
    Interp D (EqualRows R i) (AtTwo x y) ↔
    ClassOfRow (X := fun _ : I => X) (Interp D R) i x =
      ClassOfRow (X := fun _ : I => X) (Interp D R) i y := by
  let p := SubstituteRole R i (.inl ())
  let q := SubstituteRole R i (.inr ())
  change (¬ ∃ v, ¬ Interp D (EquivalentTest p q) (Sum.elim v (AtTwo x y))) ↔ _
  simp only [not_exists,not_not,equivalent_test,p,q,substitute_role]
  constructor
  · exact fun h => Subtype.ext (funext fun v => propext (h v))
  intro eq v
  exact Iff.of_eq (congrFun (congrArg Subtype.val eq) v)

omit [DecidableEq I] in
def FollowRows (links : I → T 2) (q : Bare T I) : Bare T I :=
  .ex (I := I) (.conj (.allOf fun i : I =>
    .atom (links i) (fun j => if j = 0 then .inr i else .inl i)) (.subst id Sum.inl q))

omit [DecidableEq I] in
theorem follow_rows (E : StructureOn T Y) (links : I → T 2) (q : Bare T I)
    (x y : I → Y)
    (functional : ∀ i z, E 2 (links i) (fun j => if j = 0 then x i else z) ↔ y i = z) :
    Interp E (FollowRows links q) x ↔ Interp E q y := by
  simp only [Interp,FollowRows,RealSat,comp_def,apply_ite,Sum.elim_inl,Sum.elim_inr,
    functional]
  constructor
  · rintro ⟨z,h,e⟩
    rwa [show y = z from funext h]
  exact fun g => ⟨_,fun _ => rfl,g⟩

theorem quotient_decoder (R : Matrix (fun _ : I => X)) (E : StructureOn T Y)
    (links : I → T 2) (q : Bare T I) (source : I → X → Y) (put : ∀ i, RowSort R i → Y)
    (functional : ∀ i w z, E 2 (links i) (fun j => if j = 0 then source i w else z) ↔
      put i (ClassOfRow R i w) = z)
    (read : ∀ y, Interp E q (fun i => put i (y i)) ↔ ReducedMatrix R y) (x : I → X) :
    Interp E (FollowRows links q) (fun i => source i (x i)) ↔ R x := by
  rw [follow_rows _ _ _ _ _ (fun i => functional i (x i)),read,recover_matrix]

end SparseFO
