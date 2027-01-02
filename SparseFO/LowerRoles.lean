module
public import SparseFO.CarryPairs

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable {u : I → Bare (PoolLang L) Unit} (c : ∀ i, TagCode D (u i))

variable [Finite I] {A : ∀ o, StructureOn L (X o)} (pull : RealPull A D)
include pull

theorem lower_domain (p : Bare (PoolLang L) I)
    (typed : ∀ o v, Interp (D o) p v → ∀ i, InsideTag (D o) (u i) (v i)) :
    ∃ d, SaturatedRoles (SpecOf c) A d ∧ LiftTest c A d p ∧
      ∀ o a, Interp (A o) d a ↔ ∃ v, ReadsTags c o a v ∧ Interp (D o) p v := by
  obtain ⟨d,h⟩ := read_down c pull p
  refine ⟨d,⟨?_,?_⟩,?_,h⟩
  · intro o a e
    obtain ⟨v,t,_⟩ := (h o a).mp e
    exact (picks_exist c o a).mpr ⟨_,t⟩
  · intro o a b e m z
    obtain ⟨v,t,g⟩ := (h o a).mp e
    obtain ⟨w,l⟩ := (picks_exist c o b).mp m
    cases (picks_eq c t l).mp z
    exact (h _ _).mpr ⟨_,l,g⟩
  intro o v
  constructor
  · intro e
    obtain ⟨a,g⟩ := reads_exists c o v (typed o v e)
    exact ⟨_,g,(h o a).mpr ⟨_,g,e⟩⟩
  rintro ⟨a,t,e⟩
  obtain ⟨w,l,g⟩ := (h o a).mp e
  rwa [reads_single c t l]

theorem lower_relation (r : Bare (PoolLang L) (I ⊕ I)) :
    ∃ q : Bare L (TagSlots c ⊕ TagSlots c), ∀ o a b v w, ReadsTags c o a v → ReadsTags c o b w →
      (Interp (A o) q (Sum.elim a b) ↔ Interp (D o) r (Sum.elim v w)) := by
  let l : I ⊕ I → Bare (PoolLang L) Unit := Sum.elim u u
  let e : ∀ i, TagCode D (l i) := fun i => by cases i with
    | inl i => exact c i
    | inr i => exact c i
  let f : TagSlots e → TagSlots c ⊕ TagSlots c := fun ⟨i,k⟩ => by
    cases i with
    | inl i => exact .inl ⟨i,k⟩
    | inr i => exact .inr ⟨i,k⟩
  obtain ⟨q,h⟩ := ft_pre (read_down e pull r) f
  refine ⟨q,?_⟩
  intro o a b v w hv hw
  have g : ReadsTags e o (Sum.elim a b ∘ f) (Sum.elim v w) := by
    rintro (i|i)
    · exact hv i
    exact hw i
  rw [h]
  refine ⟨?_,fun t => ⟨_,g,t⟩⟩
  rintro ⟨z,m,t⟩
  rwa [reads_single e g m]

end
end SparseFO
