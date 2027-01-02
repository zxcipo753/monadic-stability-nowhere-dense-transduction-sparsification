module
public import SparseFO.MarkLayout

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section

variable {n : ℕ} {I B : Type}

/-- The finite index bijection is part of the installed directory. The
table body uses a vector, so two reads share the stored result. -/
def storedArray [Fintype I] (f : I → B) : I → B :=
  let e := Fintype.equivFin I
  let data := Vector.ofFn (f ∘ e.symm)
  fun i => data[(e i).val]

theorem stored_array [Fintype I] (f : I → B) (i : I) : storedArray f i = f i := by
  simp [storedArray]

/-- One extra position is sufficient to hold the broadcast bit. -/
def storeColumn (x₀ : Fin n) (S : Finset (Fin n)) (f : Fin n → Bool) : Fin n → Bool :=
  let data := storedArray fun i : Option ↥S => f (i.elim x₀ Subtype.val)
  fun x => data (if h : x ∈ S then some ⟨x,h⟩ else none)

theorem store_column (x₀ : Fin n) {S : Finset (Fin n)} (f : Fin n → Bool) (x : Fin n) :
    storeColumn x₀ S f x = if x ∈ S then f x else f x₀ := by
  by_cases h : x ∈ S <;> simp [storeColumn,stored_array,h]

theorem store_count (S : Finset (Fin n)) : Fintype.card (Option ↥S) = S.card+1 := by
  simp

def sameColumn (S : Finset (Fin n)) (u : Bool) (a b : Fin n → Bool) :=
  ∀ x, (u = true → x ∈ S) → a x = b x

theorem store_simulation {Q : ℕ} {P : Type} {p : MarkProgram n Q P} {S u}
    (h : FitsRows p S u) (x₀ : Fin n) (a : MarkInput n P)
    {f : Fin n → Bool} (b : sameColumn S u f (runMarks p a)) :
    sameColumn S u (storeColumn x₀ S f) (runMarks p a) := by
  intro x m
  rw [store_column]
  split
  · exact b x m
  next e =>
    have q : u = false := Bool.eq_false_iff.mpr (fun t => e (m t))
    exact (b x₀ (by simp [q])).trans (broadcasts h a _ _ q)

end
end SparseFO
