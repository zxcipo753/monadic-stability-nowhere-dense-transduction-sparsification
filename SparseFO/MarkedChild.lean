module
public import SparseFO.ChildInputBits

@[expose] public section
open Function Finset
namespace SparseFO
variable {J Y : Type} [DecidableEq J] [DecidableEq Y] {S : J → Type}
    (i : J) (color : S i → Y → Bool) (marker : Y)

def flagColor : IndexPalette S → Y → Bool
  | .inl j,y => decide (i=j) && decide (marker=y)
  | .inr ⟨j,t⟩,y => if h : j = i then color (h ▸ t) y else false

theorem flag_color {G : Facts (S i) Unit Empty Y} (a : ∀ t y, color t y = true ↔ G.unary t y)
    (t : IndexPalette S) (y : Y) :
    flagColor i color marker t y = true ↔ (FlagHost (S := S) i G marker).unary t y := by
  rcases t with j|⟨j,t⟩
  · simp [flagColor,FlagHost]
  by_cases h : j = i
  · subst j
    simp [flagColor,FlagHost,a]
  simp [flagColor,FlagHost,h,Ne.symm h]

variable {n m : ℕ} {L : ℕ → Type} {B : Type} [Fintype B] [Encodable B]
    (a : SliceBits L m) (p : Fin m → Vertex B (Fin n))

def markedChild (σ : SliceOrder) (mark : S i → Vertex B (Fin n) → Bool)
    (edge : Vertex B (Fin n) → Vertex B (Fin n) → Bool) :=
  letI := compareVertex (B := B) (n := n)
  childData σ a (portNumber B n) p (flagColor i mark Vertex.marker) edge

theorem marked_child (σ : SliceOrder) (D : StructureOn L (Option (Fin m)))
    (r : ∀ k u v, a k u v = true ↔ D k u v) (G : Facts (S i) Unit Empty (Vertex B (Fin n)))
    (inj : Injective p) (mark : S i → Vertex B (Fin n) → Bool)
    (edge : Vertex B (Fin n) → Vertex B (Fin n) → Bool)
    (u : ∀ t y, mark t y = true ↔ G.unary t y) (e : ∀ y z, edge y z = true ↔ G.binary () y z)
    {d : ℕ} (q : StepSymbol L (IndexPalette S) d)
    (v : Fin d → Fin (Fintype.card (PortKind B)*n+1+1)) :
    inputFamily (markedChild i a p σ mark edge) d q v ↔
      stepModel D (FlagHost (S := S) i G Vertex.marker) p d q (childArguments σ d q
        ((Option.map (portNumber B n).symm ∘ finSuccEquiv _) ∘ v)) := by
  let _ := compareVertex (B := B) (n := n)
  exact child_data _ _ _ r _ _ _ inj _ _ (flag_color i mark Vertex.marker u) e _ _

end SparseFO
