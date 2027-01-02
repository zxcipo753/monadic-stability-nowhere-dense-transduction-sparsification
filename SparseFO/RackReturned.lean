module
public import SparseFO.RackEffective
public import SparseFO.ShelfTrace

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {K : Structures L} {k m : ℕ}
    (a : Fits L (k+1)) (b : ℕ → ℕ)

/-- The range of the encoder on the family, allowing arbitrary vertex names. -/
def returnedGraphs (K : Structures L) (X : Type) (E : X → X → Prop) :=
  ∃ (m : ℕ) (D : InputFamily L m), K _ (inputFamily D) ∧
    ∃ e : X ≃ Fin (encodeInput a D).2.size,
      ∀ x y, E x y ↔ (encodeInput a D).2.graph.binary () (e x) (e y)

theorem returned_simple {X : Type} {E : X → X → Prop} (g : returnedGraphs a K X E) :
    Finite X ∧ Simple E := by
  obtain ⟨m,D,_,e,h⟩ := g
  have s := simple_result a (produced a _ (deck_aligned _) D)
  exact ⟨Finite.of_injective _ e.injective,fun x t => s.1 _ ((h _ _).mp t),
    fun x y t => (h _ _).mpr (s.2 _ _ ((h _ _).mp t))⟩

theorem returned_order (valid : ValidLadders K b) (r : ℕ)
    {X : Type} {E : X → X → Prop} (g : returnedGraphs a K X E) :
    ¬ CliqueMinor E r (excludedOrder b a r) := by
  obtain ⟨m,D,mem,e,h⟩ := g
  have rep := produced a _ (deck_aligned _) D
  have u := numerical_memory _ (numeric_prices b valid) mem
  exact fun c => ban_number a _ r u rep
    (minor_push e.injective (fun x y z => (h _ _).mp z) c)

theorem returned_reader (valid : ValidLadders K b)
    (D : InputFamily L m) (mem : K _ (inputFamily D)) :
    let r := encodeInput a D
    ∃ h : r.1 < selectedCut b a + 2,
      let i : Fin (selectedCut b a + 2) := ⟨r.1,h⟩
      CorrectGraph (FlagHost (S := fun j : Fin (selectedCut b a + 2) =>
        rackTags a j) i r.2.graph r.2.marker) (compiledReader b a) (inputFamily D) r.2.point := by
  intro r
  have rep : Represents a D r := produced a _ (deck_aligned _) D
  have u := numerical_memory _ (numeric_prices b valid) mem
  have h : r.1 < selectedCut b a + 2 := Nat.lt_succ_of_le (selected_number a _ u rep.1)
  let i : Fin (selectedCut b a + 2) := ⟨r.1,h⟩
  exact ⟨h,guarded_reader (S := fun j : Fin (selectedCut b a + 2) => rackTags a j) _
    i (List.mem_finRange _) _ _ (fun j => rackReader a j) (rack_read rep)⟩

theorem returned_size (valid : ValidLadders K b)
    (D : InputFamily L m) (mem : K _ (inputFamily D)) (d : ℕ) {ε : ℝ} (slack : tolerance d ≤ ε) :
    let H := (encodeInput a D).2
    (H.size:ℝ)+EdgeNumber (H.graph.binary ()) univ ≤ outputConstant b a d*((m:ℝ)+2)^(1+ε) := by
  have u := numerical_memory _ (numeric_prices b valid) mem
  exact (stamped_output a _ d u (produced a _ (deck_aligned _) D)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) (add_le_add_right slack 1)) (by positivity))

end SparseFO
