module
public import SparseFO.Contractions

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X B : Type} {F : B → X → X → Prop} {d : ℕ} {π ρ : X → X}
  {R : X → X → Prop}

def Coarsens (π ρ : X → X) := ∀ x y, π x = π y → ρ x = ρ y
def Inside (π : X → X) (R : X → X → Prop) := ∀ x y, π x = π y → R x y

theorem fuse_coarsens (a b : X) (π : X → X) : Coarsens π (Fuse a b π) :=
  fun x y h => by simp only [Fuse,h]

theorem fuse_inside (r : Equivalence R) (h : Inside π R) {a b : X} (e : R a b) :
    Inside (Fuse (π a) (π b) π) R := by
  intro x y q
  unfold Fuse at q
  split at q <;> split at q
  · rename_i u v
    exact r.trans (h _ _ u) (r.symm (h _ _ v))
  · rename_i u _
    exact r.trans (h _ _ u) (r.trans e (h _ _ q))
  · rename_i _ v
    exact r.trans (h _ _ q) (r.trans (r.symm e) (r.symm (h _ _ v)))
  exact h _ _ q

theorem fuse_shorter [Fintype X] {a b : X} (h : a ≠ b) (u : a ∈ Set.range π)
    (v : b ∈ Set.range π) : (univ.image (Fuse a b π)).card < (univ.image π).card := by
  obtain ⟨x,rfl⟩ := u
  obtain ⟨y,rfl⟩ := v
  apply card_lt_card
  constructor
  · intro z g
    obtain ⟨w,_,rfl⟩ := mem_image.mp g
    unfold Fuse; split <;> exact mem_image_of_mem _ (mem_univ _)
  intro g
  obtain ⟨w,_,e⟩ := mem_image.mp (g (mem_image_of_mem π (mem_univ x)))
  unfold Fuse at e; split at e <;> grind

/-- A coarsening can be realized by actual mergers of occupied labels
when every intermediate partition satisfies the same red bound. -/
theorem interpolate_parts [Fintype X] (r : Equivalence R) (start : Inside π R)
    (step : ∀ ρ, Coarsens π ρ → Inside ρ R → Nonempty (RedMap F d ρ))
    (done : ∀ ρ, Inside ρ R → (∀ x y, R x y → ρ x = ρ y) → Contracts F d ρ) :
    Contracts F d π := by
  suffices aux : ∀ m, ∀ ρ, (univ.image ρ).card ≤ m → Coarsens π ρ → Inside ρ R →
      Contracts F d ρ from aux _ π le_rfl (fun _ _ e => e) start
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro ρ c g h
    by_cases t : ∀ x y, R x y → ρ x = ρ y
    · exact done _ h t
    push Not at t
    obtain ⟨x,y,e,u⟩ := t
    have a : ρ x ∈ Set.range ρ := ⟨x,rfl⟩
    have b : ρ y ∈ Set.range ρ := ⟨y,rfl⟩
    exact .merge (step _ g h).some _ _ u a b
      (ih _ ((fuse_shorter u a b).trans_le c) _ le_rfl
        (fun i j l => fuse_coarsens _ _ _ i j (g i j l)) (fuse_inside r h e))

def FewLabels (p : X → ℕ) (π : X → X) (k : ℕ) :=
  ∀ a, ∃ s : Finset X, s.card ≤ k ∧ ∀ x, p x = a → π x ∈ s

theorem labels_shrink {p : X → ℕ} {k : ℕ} (g : FewLabels p π k) (e : Coarsens π ρ) :
    FewLabels p ρ k := by
  intro a
  obtain ⟨s,c,h⟩ := g a
  let S := s.filter fun y => ∃ x, π x = y
  have u (y : ↥S) : ∃ x, π x = y.val := (mem_filter.mp y.property).2
  choose f hf using u
  refine ⟨S.attach.image (ρ ∘ f),card_image_le.trans ?_,?_⟩
  · rw [card_attach]; exact (card_filter_le _ _).trans c
  intro x b
  let y : ↥S := ⟨π x,mem_filter.mpr ⟨h x b,x,rfl⟩⟩
  exact mem_image.mpr ⟨y,mem_attach _ _,e _ _ (hf y)⟩

theorem labels_by_code {p : X → ℕ} {I : Type} [Fintype I]
    (g : ∀ a, ∃ f : X → I, ∀ x y, p x = a → p y = a → f x = f y → π x = π y) :
    FewLabels p π (Fintype.card I) := by
  intro a
  obtain ⟨f,h⟩ := g a
  let S := univ.filter fun i => ∃ x, p x = a ∧ f x = i
  have u (i : ↥S) : ∃ x, p x = a ∧ f x = i.val := (mem_filter.mp i.property).2
  choose v hv using u
  refine ⟨S.attach.image (π ∘ v),card_image_le.trans ?_,?_⟩
  · rw [card_attach]; exact card_le_univ _
  intro x e
  let y : ↥S := ⟨f x,mem_filter.mpr ⟨mem_univ _,x,e,rfl⟩⟩
  exact mem_image.mpr ⟨y,mem_attach _ _,h _ _ (hv y).1 e (hv y).2⟩

end
end SparseFO
