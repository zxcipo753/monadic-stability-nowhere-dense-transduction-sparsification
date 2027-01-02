module
public import SparseFO.RackReturned

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {K : Structures L} {P X Y : Type} {m n : ℕ}

/-- An input may number the elements of a member of K in any order. -/
def Relabelled (K : Structures L) : Structures L :=
  fun X D => ∃ (Y : Type) (e : X ≃ Y), K _ (pushModel e D)

theorem renamed_ladder (e : X ≃ Y) (D : StructureOn L X) (p : BlockFO L P 1 1)
    (M : P → Finset X) (h : Ladder (Evaluate D p M) n) :
    Ladder (Evaluate (pushModel e D) p (pushMarks e M)) n := by
  obtain ⟨a,b,t⟩ := h
  refine ⟨fun i => e ∘ a i,fun i => e ∘ b i,?_⟩
  intro i j
  have u : Sum.elim (e ∘ a i) (e ∘ b j) = e ∘ Sum.elim (a i) (b j) := by
    funext s; cases s <;> rfl
  rw [Evaluate,u,push_truth]
  exact t i j

theorem renamed_stable (fin : ∀ X D, K X D → Finite X) (low : HalfStable K) :
    StableInput (Relabelled K) := by
  refine ⟨?_,bounds_to_half ?_⟩
  · rintro X D ⟨Y,e,h⟩
    have := fin _ _ h
    exact Finite.of_injective _ e.injective
  intro P _ f
  obtain ⟨u,b⟩ := half_to_bounds fin low P f
  refine ⟨u,?_⟩
  rintro X D ⟨Y,e,h⟩ M t
  exact b _ _ h _ (renamed_ladder e D _ _ t)

theorem numbered_family (D : StructureOn L X) (mem : K _ D) (e : X ≃ Fin m)
    (A : InputFamily L m) (eq : inputFamily A = pushModel e D) :
    Relabelled K _ (inputFamily A) := by
  refine ⟨X,e.symm,?_⟩
  rw [eq,show pushModel e.symm (pushModel e D) = D by
    funext n r v
    exact congrArg (D n r) (funext fun _ => e.symm_apply_apply _)]
  exact mem

theorem dense_present (D : StructureOn L X) (e : X ≃ Fin m) :
    ∃ A : InputFamily L m, inputFamily A = pushModel e D ∧
      ∀ s, ∃ f, A s = RelationData.dense f := by
  classical
  let val (s : SymbolSet L) (i : Fin (m^s.1)) :=
    decide (pushModel e D s.1 s.2 ((lexSlots m s.1).symm i))
  refine ⟨fun s => .dense (val s),?_,fun s => ⟨_,rfl⟩⟩
  funext n r v
  simp [inputFamily,relationTruth,val]

theorem decode_numbering {U W : Type} {G : Facts U Unit Empty W} {R : GraphReader L U}
    {D : StructureOn L X} {e : X ≃ Y} {x : Y → W} (ok : CorrectGraph G R (pushModel e D) x) :
    CorrectGraph G R D (x ∘ e) := by
  refine ⟨ok.1.comp e.injective,fun y => (ok.2.1 y).trans
    (show (∃ j, x j = y) ↔ ∃ i, (x ∘ e) i = y from
      ⟨fun ⟨j,h⟩ => ⟨e.symm j,by simpa using h⟩,fun ⟨i,h⟩ => ⟨e i,h⟩⟩),?_⟩
  intro n r v
  exact (ok.2.2 n r (e ∘ v)).trans
    (iff_of_eq (congrArg (D n r) (funext fun _ => e.symm_apply_apply _)))

theorem interp_numbering (D : StructureOn L X) (e : X ≃ Y) (p : Bare L Empty) :
    Interp (pushModel e D) p Empty.elim ↔ Interp D p Empty.elim := by
  have h : pushMarks e (Empty.elim : Empty → Finset X) = Empty.elim :=
    funext fun x => x.elim
  simpa only [Interp,h] using push_empty e D p Empty.elim

variable [ShelfKeys L]

theorem renamed_valid {b : ℕ → ℕ} (u : ValidLadders K b) : ValidLadders (Relabelled K) b := by
  rintro n j X D ⟨Y,e,h⟩ M bad
  exact u n j _ _ h _ (renamed_ladder e D _ _ bad)

theorem dense_actual (r : L n) (m : ℕ) : m^n ≤ denseEntries L m :=
  single_le_sum (f := fun s : SymbolSet L => m^s.1) (fun _ _ => Nat.zero_le _)
    (mem_univ (⟨n,r⟩ : SymbolSet L))

end SparseFO
