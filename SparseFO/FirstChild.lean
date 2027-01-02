module
public import SparseFO.ChildTables

@[expose] public section
open Function Finset
namespace SparseFO
open scoped Classical
noncomputable section
variable {L : ℕ → Type} {X Y W U B N J T : Type} {n m k : ℕ}

variable (G : SchemeData L) (D : StructureOn L (Fin 0))

def priorFlags (D : StructureOn L (Fin 0)) (z : L 0) := decide (D 0 z Fin.elim0)

theorem empty_match :
    PortMatch (GraphHost (ReadBits (noRows G (priorFlags D)))) (BuiltHost G.desc D)
      (Fin.elim0 (α := Vertex G.labels Empty)) (LocalPoint G.desc D)
      Vertex.marker Vertex.marker := by
  let f : Empty → QNode G.desc.book D := Empty.elim
  have : IsEmpty (QNode G.desc.book D) :=
    ⟨fun x => isEmptyElim ((code_onto G.desc.book x).choose G.desc.book.first)⟩
  have b : Bijective f := ⟨fun x => x.elim,fun x => isEmptyElim x⟩
  let g := MapPorts (B := G.labels) f
  have u : Bijective g := ⟨lift_inj b.1,lift_onto b.2⟩
  let F := ReadBits (noRows G (priorFlags D))
  let H := LocalFacts G.desc D
  have l : ∀ t x, F.unary t x ↔ H.unary t (f x) := fun _ x => x.elim
  have z : ∀ t, F.bit t ↔ H.bit t := fun t => decide_eq_true_iff
  have r : ∀ t x y, F.binary t x y ↔ H.binary t (f x) (f y) := fun _ x => x.elim
  exact ⟨Equiv.ofBijective g u,rfl,fun i => i.elim0,lift_colors l z,lift_edge b.1 r⟩

variable (S : ℕ → SchemeData L) (R : InputFamily L (m+1))

def starterGraph (S : ℕ → SchemeData L) (R : InputFamily L (m+1)) (k : ℕ) :=
  let D := prefixReduct (extensionData R 0)
  FlagHost (S := fun t : Fin (k+2) => SchemeColors (WithEmpty S t)) 0
    (GraphHost (ReadBits (noRows (S 0) (priorFlags D)))) Vertex.marker

theorem first_child [Fintype (PositiveSymbols L)] (j : Fin (k+2)) (h : DecodedAt S k (prefixReduct (extensionData R 0)) j) :
    j = 0 ∧ ∃ e : Option (Vertex (S 0).labels Empty) ≃ Fin (childCard S R 0 j),
      inputFamily (childInput S R 0 j) = pushModel e
        (stepModel (extensionData R 0) (starterGraph S R k) Fin.elim0) := by
  have z : j = 0 := Fin.ext (selected_unique h.1 (.inl ⟨(inferInstance : IsEmpty (Fin 0)),rfl⟩))
  subst j
  let D := prefixReduct (extensionData R 0)
  let _ : Finite (oldVertices S R 0 0) := finite_host _ _
  have u := flag_match (A := fun t : Fin (k+2) => SchemeColors (WithEmpty S t)) 0 (empty_match (S 0) D)
  obtain ⟨e,_,_,a⟩ := match_numbering (W := oldVertices S R 0 0) u (extensionData R 0)
  exact ⟨rfl,e,a⟩

end
end SparseFO
