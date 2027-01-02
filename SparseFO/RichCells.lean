module
public import SparseFO.IndependentColumns

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {X C : Type} {k l : ℕ} {F : X → X → C} {s t : Set X}

def RichCell (F : X → X → C) (s t : Set X) (l : ℕ) :=
  ManyColumns F s t l ∨ ManyColumns (flip F) t s l

theorem enough_columns [Finite X] [Fintype C] [Nonempty C] (w : RichCell F s t l)
    (big : k ≤ l) (more : Fintype.card C ^ k < l) : ManyColumns F s t k := by
  rcases w with ⟨p,h⟩|⟨p,h⟩
  · exact ⟨fun i => p (Fin.castLE big i),h.comp (Fin.castLE_injective big)⟩
  let words := fun y : ↥t => fun x : ↥s => F x.val y.val
  let A := ↥(Set.range words)
  have fin : Finite A := Set.finite_range _
  let _ := Fintype.ofFinite A
  have bound : k ≤ Fintype.card A := by
    by_contra! bad
    let code := fun i : Fin l => fun a : A => a.val (p i)
    have inj : Injective code := by
      intro i j e
      apply h
      funext y
      exact congrFun e ⟨words y,y,rfl⟩
    have z := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin,Fintype.card_fun] at z
    exact more.not_ge (z.trans (Nat.pow_le_pow_right Fintype.card_pos bad.le))
  let e : Fin k ↪ A := ⟨(Fintype.equivFin A).symm ∘ Fin.castLE bound,
    (Fintype.equivFin A).symm.injective.comp (Fin.castLE_injective bound)⟩
  choose b hb using fun i => (e i).property
  refine ⟨b,fun i j h => e.injective (Subtype.ext ?_)⟩
  exact (hb i).symm.trans (h.trans (hb j))

def OrderedStrips (O : X → X → Prop) (s : ℕ → Set X) (t : ℕ) :=
  (∀ i, i < t → (s i).Nonempty) ∧
    ∀ i j, i < j → j < t → ∀ x ∈ s i, ∀ y ∈ s j, O x y

def RichGrid (O : X → X → Prop) (F : X → X → C) (k t : ℕ) :=
  ∃ s u, OrderedStrips O s t ∧ OrderedStrips O u t ∧
    ∀ i j, i < t → j < t → RichCell F (s i) (u j) k

end
end SparseFO
