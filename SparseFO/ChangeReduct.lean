module
public import SparseFO.GroundOutput
public import SparseFO.SeedHosts

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {J : ℕ → Type} {H : Structures J}

/-- Forward implication for arbitrary relational hosts, including empty
orders and vocabularies with symbols of arity zero. -/
theorem change_reduct (h : StableOrderCover H) : SparseOrderCover H := by
  obtain ⟨L,fin,C,k,low,dep,c,pc,P,f,T,via⟩ := h
  have small (o : HostIndex C) : Finite o.carrier ∧ ForestOrder o.order := by
    rcases o.mem with m|⟨s,g⟩
    · exact k _ _ _ m
    exact ⟨inferInstance,g⟩
  have : ∀ o : HostIndex C, Finite o.carrier := fun o => (small o).1
  have : ∀ n, Countable (L n) := fun n => by have := finite_arity L n; infer_instance
  exact relational_cover (fun o : HostIndex C => o.order) (fun o => o.data)
    (host_bounds C low) (fun o => (small o).2) (host_matrices C k dep) pc
    (chain_cover (select_host C k) via)

/-- Theorem D. The two graph constructions preserve the original
one-way coverage, with joint dependence in the ordered language. -/
theorem changing_the_reduct (H : Structures J) :
    (StableOrderCover H ↔ SparseOrderCover H) ∧
    (SparseOrderCover H ↔ MatchingOrderCover H) ∧
    (MatchingOrderCover H ↔ StableOrderCover H) :=
  ⟨⟨change_reduct,sparse_to_stable⟩,⟨sparse_to_matching,fun h =>
    change_reduct (matching_to_stable h)⟩,⟨matching_to_stable,fun h =>
    sparse_to_matching (change_reduct h)⟩⟩

end
end SparseFO
