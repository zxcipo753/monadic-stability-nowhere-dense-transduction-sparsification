module
public import SparseFO.MatrixBijection
public import SparseFO.VisitScheme

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {X Y W U B N J T : Type} {n m k : ℕ}

variable {D : Facts T Unit Empty Y} {F : Facts T Unit Empty W}
    {p : X → Y} {q : X → W} {y : Y} {z : W}

theorem match_slices (h : PortMatch D F p q y z) (R : StructureOn L (Option X)) :
    ∃ e : Option Y ≃ Option W, e none = none ∧ (∀ x, e (some (p x)) = some (q x)) ∧
      ∀ n (r : StepSymbol L T n) u,
        stepModel R D p n r u ↔ stepModel R F q n r (e ∘ u) := by
  obtain ⟨f,_,pt,mark,edge⟩ := h
  let e := Equiv.optionCongr f
  have a (v : Option Y) (b : Y) : e v = some (f b) ↔ v = some b :=
    by change e v = e (some b) ↔ _; exact e.injective.eq_iff
  refine ⟨e,rfl,fun x => congrArg some (pt x),?_⟩
  intro n r u
  cases r with
  | old =>
    simp only [stepModel,comp_apply]
    cases u 0 <;> rfl
  | color t =>
    simp only [stepModel,comp_apply]
    constructor
    · rintro ⟨v,h,m⟩
      exact ⟨f v,(a _ _).mpr h,(mark _ _).mp m⟩
    rintro ⟨v,h,m⟩
    obtain ⟨b,rfl⟩ := f.surjective v
    exact ⟨b,(a _ _).mp h,(mark _ _).mpr m⟩
  | edge =>
    simp only [stepModel,comp_apply]
    constructor
    · rintro ⟨v,w,h,g,m⟩
      exact ⟨f v,f w,(a _ _).mpr h,(a _ _).mpr g,(edge _ _).mp m⟩
    rintro ⟨v,w,h,g,m⟩
    obtain ⟨b,rfl⟩ := f.surjective v
    obtain ⟨c,rfl⟩ := f.surjective w
    exact ⟨b,c,(a _ _).mp h,(a _ _).mp g,(edge _ _).mpr m⟩
  | cut r J _ =>
    simp only [stepModel,comp_apply,← pt,a]

theorem match_numbering (h : PortMatch D F p q y z) (R : StructureOn L (Option X))
    [Finite W] :
    ∃ e : Option Y ≃ Fin (Nat.card (Option W)), e none = Finite.equivFin _ none ∧
      (∀ x, e (some (p x)) = Finite.equivFin _ (some (q x))) ∧
      inputFamily (indexedCopy (stepModel R F q)) = pushModel e (stepModel R D p) := by
  obtain ⟨f,b,c,g⟩ := match_slices h R
  let j := Finite.equivFin (Option W)
  refine ⟨f.trans j,congrArg j b,fun x => congrArg j (c x),?_⟩
  rw [indexedCopy,dense_copy]
  funext n r u
  apply propext
  unfold pushModel
  rw [g]
  have t : f ∘ ((f.trans j).symm ∘ u) = j.symm ∘ u := by funext i; simp
  rw [t]

end
end SparseFO
