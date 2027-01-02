module
public import SparseFO.BookAddress

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {Ω : Type 1} {X : Ω → Type} {I A V : Type} {L : ℕ → Type} [DecidableEq I]
  [Finite A] (P : SortBook L I A) (D : ∀ o, StructureOn L (X o)) (x : ∀ o, X o)

def pointedBase (o : Ω) := Colored (D o) (fun _ : Unit => ({x o} : Set (X o)))
def addressMap (o : Ω) := addressNode P (D o)
def forgetNode (o : Ω) (y : QNode P (D o)) :=
  if e : ∃ z, QReal P (D o) z = y then e.choose else x o

theorem forget_real (o : Ω) (z : X o) :
    forgetNode P D x o (QReal P (D o) z) = z := by
  have e : ∃ a, QReal P (D o) a = QReal P (D o) z := ⟨z,rfl⟩
  rw [forgetNode,dite_eq_left e]
  exact real_inj P _ e.choose_spec

theorem forget_address (o : Ω) (v : Address I A → X o) :
    forgetNode P D x o (addressMap P D o v) =
      if pickTag P (D o) v = P.real then v headPlace else x o := by
  split
  next e =>
    have u := address_shows P (D o) v
    rw [e,show v ∘ payload P P.real = fun _ => v headPlace by funext i; simp [payload]] at u
    have g : addressMap P D o v = QReal P (D o) (v headPlace) :=
      code_single P u ⟨real_code _ _ _,rfl⟩
    rw [g,forget_real]
  next e =>
    exact dite_eq_right (fun h => e ((real_range P _).mpr h))

theorem pointed_test (p : Bare L V) :
    FamilyTest (pointedBase D x) (fun o => Interp (D o) p) :=
  ⟨LiftOld Unit p,fun o v => lift_old (pointedBase D x o) p Empty.elim v⟩

variable [Finite I]

theorem selected_test (i : I) :
    FamilyTest (pointedBase D x) (fun o v => selectedTag P (D o) v i) := by
  let E := pointedBase D x
  have u (j : I) : FamilyTest E (fun _ (v : Address I A → _) =>
      j ≠ i → v (addressTag j) = v headPlace) :=
    ft_congr (ft_or (ft_const E (j = i)) (ft_eq E (addressTag j) headPlace))
      (fun _ _ => by tauto)
  exact ft_and (ft_const E _) (ft_and (ft_not (ft_eq E (addressTag i) headPlace))
    (ft_and (ft_all u) (ft_pre (pointed_test D x (QDom P i)) addressArg)))

theorem chosen_test (i : I) :
    FamilyTest (pointedBase D x) (fun o v => pickTag P (D o) v = i) :=
  ft_congr (ft_or (selected_test P D x i) (ft_and (ft_const _ (P.real = i))
    (ft_not (ft_some (selected_test P D x))))) (fun o v => (pick_address_eq P (D o) v i).symm)

theorem address_value_test :
    FamilyTest (pointedBase D x) (fun o (v : Unit ⊕ Address I A → _) =>
      v (.inl ()) = forgetNode P D x o (addressMap P D o (v ∘ Sum.inr))) := by
  let E := pointedBase D x
  have tag := ft_pre (chosen_test P D x P.real) (Sum.inr (α := Unit))
  have named : FamilyTest E (fun o (v : Unit ⊕ Address I A → _) => v (.inl ()) = x o) :=
    ⟨.atom (k := 1) (.inr ((),0)) (fun _ => .inl ()),fun _ _ => Iff.rfl⟩
  apply ft_congr (ft_or (ft_and tag (ft_eq E (.inl ()) (.inr headPlace)))
    (ft_and (ft_not tag) named))
  intro o v
  rw [forget_address]
  split <;> simp_all only [comp_apply] <;> tauto

end
end SparseFO
