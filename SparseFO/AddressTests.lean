module
public import SparseFO.BookProjection

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {Ω : Type 1} {X : Ω → Type} {I A V : Type} {L : ℕ → Type} [DecidableEq I]
  [Finite A] [Finite I] (P : SortBook L I A) (D : ∀ o, StructureOn L (X o)) (x : ∀ o, X o)

theorem address_pulls [Finite V] (u : QExpr P V) :
    Pulls (pointedBase D x) (addressMap P D) (fun o => u.run (D o)) := by
  apply ft_congr (ft_some fun t : V → I => ft_and
    (ft_all fun j => ft_pre (chosen_test P D x (t j)) (Prod.mk j))
    (ft_pre (pointed_test D x (u.code t)) (fun z : V × A => (z.1,payload P (t z.1) z.2))))
  intro o v
  let tag : V → I := fun j => pickTag P (D o) (v ∘ Prod.mk j)
  have read := u.sound (D o) tag (fun z => v (z.1,payload P (tag z.1) z.2))
    (Decoded (addressMap P D o) v) (fun j => address_shows P (D o) (v ∘ Prod.mk j))
  constructor
  · rintro ⟨t,h,p⟩
    have eq : tag = t := funext h
    subst t
    exact read.mp p
  exact fun h => ⟨tag,fun _ => rfl,read.mpr h⟩

theorem address_kernel : uniformKernel (pointedBase D x) (addressMap P D) :=
  ft_pre (address_pulls P D x (QEqual (V := TwoRoles) (.inl ()) (.inr ())))
    (fun z => Sum.elim (fun _ => Sum.inl z.2) (fun _ => Sum.inr z.2) z.1)

theorem book_projection [∀ o, Nontrivial (X o)] :
    ProjectionData (pointedBase D x) (addressMap P D) (forgetNode P D x) :=
  ⟨fun o => address_onto P (D o),fun o z => ⟨_,forget_real P D x o z⟩,
    address_kernel P D x,address_value_test P D x⟩

end
end SparseFO
