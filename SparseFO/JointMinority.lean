module
public import SparseFO.JointPorts
public import SparseFO.PortSize

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {I A B U T P : Type} [DecidableEq I] [Finite A] [Finite I]
    (F : Description L I A U B) (K : Structures L)

structure MarkedStep (T P : Type) where
  carrier : Type
  rich : Nontrivial carrier
  input : StructureOn L (Option carrier)
  mem : K _ input
  ok : Interp (prefixReduct input) (SortCheck F) Empty.elim
  graph : Facts T Unit Empty (Vertex B (QNode F.book (prefixReduct input)))
  edge : graph.binary () = Edge (LocalFacts F (prefixReduct input))
  ink : P → Finset (Option (Vertex B (QNode F.book (prefixReduct input))))

variable [∀ n, Countable (L n)] [Finite T] [Finite P] [Finite B]

theorem large_step_bound (low : SingletonBounds K) (p : BlockFO (StepSymbol L T) P 1 1) :
    ∃ n, ∀ u : MarkedStep F K T P,
      ¬ Ladder (Evaluate (stepModel u.input u.graph (LocalPoint F (prefixReduct u.input))) p u.ink) n := by
  let _ : ∀ u : MarkedStep F K T P, Nontrivial u.carrier := MarkedStep.rich
  exact joint_ladders (X := fun u : MarkedStep F K T P => u.carrier) F
    MarkedStep.input MarkedStep.graph MarkedStep.ink low
    (fun u => Classical.arbitrary u.carrier) MarkedStep.mem MarkedStep.ok MarkedStep.edge p

omit [∀ n, Countable (L n)] [Finite T] [Finite P] in
theorem tiny_step_bound {X : Type} [Subsingleton X] [Finite X] (D : StructureOn L X)
    {R : (Fin 1 → Option (Vertex B (QNode F.book D))) →
      (Fin 1 → Option (Vertex B (QNode F.book D))) → Prop} :
    ¬ Ladder R (Nat.card (PortLabels B)*(Nat.card I+1)+2) := by
  let _ := finite_host F D
  let _ : Finite (QNode F.book D) :=
    Finite.of_injective (Vertex.base (B := B)) (fun _ _ e => Vertex.base.inj e)
  let _ := Fintype.ofFinite (Vertex B (QNode F.book D))
  have sz := (port_card (B := B) (Y := QNode F.book D)).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.card_le_card_of_injective _
      (small_node F D)) 1))
  rintro ⟨a,b,h⟩
  have inj : Injective (fun i => a i 0) :=
    fun i j e => ladder_injective h (funext fun k => by rw [Subsingleton.elim k 0]; exact e)
  have bnd := Nat.card_le_card_of_injective _ inj
  have p : Nat.card (Option (Vertex B (QNode F.book D))) = Nat.card (Vertex B (QNode F.book D)) + 1 := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_option]
  rw [Nat.card_fin,p] at bnd
  omega

theorem fixed_step_bound (low : SingletonBounds K) (p : BlockFO (StepSymbol L T) P 1 1) :
    ∃ n, ∀ (X : Type) [Finite X] (D : StructureOn L (Option X)), K _ D →
      (Nontrivial X → Interp (prefixReduct D) (SortCheck F) Empty.elim) →
      ∀ G : Facts T Unit Empty (Vertex B (QNode F.book (prefixReduct D))),
      G.binary () = Edge (LocalFacts F (prefixReduct D)) →
      ∀ M, ¬ Ladder (Evaluate (stepModel D G (LocalPoint F (prefixReduct D))) p M) n := by
  obtain ⟨n,h⟩ := large_step_bound F K low p
  refine ⟨max n (Nat.card (PortLabels B)*(Nat.card I+1)+2),?_⟩
  intro X _ D m pass G edge M lad
  rcases subsingleton_or_nontrivial X with tiny|large
  · exact tiny_step_bound F (prefixReduct D) (truncate_ladder (le_max_right _ _) lad)
  exact h ⟨X,large,D,m,pass large,G,edge,M⟩ (truncate_ladder (le_max_left _ _) lad)

end
end SparseFO
