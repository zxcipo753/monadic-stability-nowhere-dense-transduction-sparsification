module
public import SparseFO.ChildLookup

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {m n d : ℕ} {Y T : Type}

abbrev SliceOrder := ∀ k (J : Finset (Fin k)), OldPosition J ≃ Fin (Fintype.card (OldPosition J))

def numberedSlice : SliceOrder := fun _ _ => Encodable.fintypeEquivFin

def childCell (σ : SliceOrder) (a : SliceBits L m) (back : Option Y → Option (Fin m))
    (color : T → Y → Bool) (edge : Y → Y → Bool) :
    ∀ k, StepSymbol L T k → (Fin k → Option Y) → Bool
  | _,.old,v => (v 0).isSome
  | _,.color t,v => ((v 0).map (color t)).getD false
  | _,.edge,v => ((v 0).bind fun y => (v 1).map (edge y)).getD false
  | _,.cut r J _,v => sliceRead a back r J (v ∘ σ _ J)

/-- Reorder the remaining arguments when comparing two choices of slot
numbering. No ordering is needed on the original relation symbols. -/
noncomputable def childArguments (σ : SliceOrder) : ∀ k, StepSymbol L T k →
    (Fin k → Option Y) → (Fin k → Option Y)
  | _,.cut _ J _,v => v ∘ σ _ J ∘ (cutIndex J).symm
  | _,.old,v | _,.color _,v | _,.edge,v => v

theorem child_cell (σ : SliceOrder) (a : SliceBits L m) (D : StructureOn L (Option (Fin m)))
    (r : ∀ k u v, a k u v = true ↔ D k u v)
    (G : Facts T Unit Empty Y) (p : Fin m → Y) (back : Option Y → Option (Fin m))
    (ok : ∀ y x, back y = some x ↔ y = some (p x)) (color : T → Y → Bool) (edge : Y → Y → Bool)
    (u : ∀ t y, color t y = true ↔ G.unary t y) (e : ∀ y z, edge y z = true ↔ G.binary () y z)
    (q : StepSymbol L T d) (v : Fin d → Option Y) :
    childCell σ a back color edge d q v = true ↔
      stepModel D G p d q (childArguments σ d q v) := by
  cases q with
  | old => rfl
  | color t =>
    simp only [childCell,stepModel,childArguments]
    cases v 0 <;> simp [u]
  | edge =>
    simp only [childCell,stepModel,childArguments]
    cases v 0 <;> cases v 1 <;> simp [e]
  | cut j J h =>
    simp only [childCell,stepModel,childArguments,child_slice_read a back ok,r,
      comp_apply,Equiv.symm_apply_apply]

def childData [DecidableEq Y] (σ : SliceOrder) (a : SliceBits L m)
    (encode : Y ≃ Fin n) (p : Fin m → Y) (color : T → Y → Bool) (edge : Y → Y → Bool) :
    InputFamily (StepSymbol L T) (n+1) :=
  let back := findSources p encode
  let name := Option.map encode.symm ∘ finSuccEquiv n
  fun q => .dense (portVector fun i =>
    childCell σ a back color edge _ q.2 (name ∘ (lexSlots _ _).symm i))

theorem child_data [DecidableEq Y] (σ : SliceOrder) (a : SliceBits L m) (D : StructureOn L (Option (Fin m)))
    (r : ∀ k u v, a k u v = true ↔ D k u v) (G : Facts T Unit Empty Y)
    (encode : Y ≃ Fin n) (p : Fin m → Y) (inj : Injective p) (color : T → Y → Bool)
    (edge : Y → Y → Bool) (u : ∀ t y, color t y = true ↔ G.unary t y)
    (e : ∀ y z, edge y z = true ↔ G.binary () y z)
    (q : StepSymbol L T d) (v : Fin d → Fin (n+1)) :
    inputFamily (childData σ a encode p color edge) d q v ↔
      stepModel D G p d q (childArguments σ d q
        ((Option.map encode.symm ∘ finSuccEquiv n) ∘ v)) := by
  simp only [inputFamily,childData,port_vector,relationTruth,Equiv.symm_apply_apply]
  exact child_cell σ a D r G p _ (find_sources inj encode) _ _ u e _ _

end SparseFO
