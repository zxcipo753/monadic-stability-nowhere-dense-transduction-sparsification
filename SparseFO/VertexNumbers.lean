module
public import SparseFO.ChildMachine

@[expose] public section
open Function Finset
namespace SparseFO
variable {B U N : Type} [Fintype B] [Encodable B] {m n : ℕ}

abbrev PortKind (B : Type) := Unit ⊕ B ⊕ B

def decomposePort : Vertex B (Fin n) ≃ Option (PortKind B × Fin n) where
  toFun
    | .marker => none
    | .base i => some (.inl (),i)
    | .left b i => some (.inr (.inl b),i)
    | .right b i => some (.inr (.inr b),i)
  invFun
    | none => .marker
    | some (.inl _,i) => .base i
    | some (.inr (.inl b),i) => .left b i
    | some (.inr (.inr b),i) => .right b i
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with _|⟨(_|(_|_)),i⟩ <;> rfl

def portNumber (B : Type) [Fintype B] [Encodable B] (n : ℕ) :
    Vertex B (Fin n) ≃ Fin (Fintype.card (PortKind B)*n+1) :=
  decomposePort.trans ((Equiv.optionCongr ((Equiv.prodCongr Encodable.fintypeEquivFin
    (Equiv.refl _)).trans finProdFinEquiv)).trans (finSuccEquiv _).symm)

def compareVertex : DecidableEq (Vertex B (Fin n)) :=
  fun u v => decidable_of_iff (portNumber B n u = portNumber B n v)
    (portNumber B n).injective.eq_iff

omit [Fintype B] [Encodable B] in
theorem port_kind_count [Fintype B] :
    Fintype.card (PortKind B) = 1+2*Fintype.card B := by
  simp [PortKind,two_mul]

variable [DecidableEq B] {L : ℕ → Type}

def numberChild (σ : SliceOrder) (a : SliceBits L m) (f : BitTables U B N (Fin n))
    (p : Fin m → Vertex B (Fin n)) :=
  letI := compareVertex (B := B) (n := n)
  childData σ a (portNumber B n) p (MarkBit f) (EdgeBit f)

theorem number_child (σ : SliceOrder) (a : SliceBits L m) (D : StructureOn L (Option (Fin m)))
    (r : ∀ k u v, a k u v = true ↔ D k u v) (f : BitTables U B N (Fin n))
    (p : Fin m → Vertex B (Fin n)) (inj : Injective p) {d : ℕ} (q : StepSymbol L (Tag U B N) d)
    (v : Fin d → Fin (Fintype.card (PortKind B)*n+1+1)) :
    inputFamily (numberChild σ a f p) d q v ↔
      stepModel D (GraphHost (ReadBits f)) p d q (childArguments σ d q
        ((Option.map (portNumber B n).symm ∘ finSuccEquiv _) ∘ v)) := by
  let _ := compareVertex (B := B) (n := n)
  exact child_data _ _ _ r _ _ _ inj _ _ (mark_bit f) (edge_bit f) _ _

end SparseFO
