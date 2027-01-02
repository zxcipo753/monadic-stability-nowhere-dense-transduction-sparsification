module
public import SparseFO.JointMinority
public import SparseFO.PrefixBounds

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {K : Structures L} {S : ℕ → SchemeData L} {k : ℕ}
    {X : Type}

/-- The actual intermediate input, including every unary flag on the
old graph, the new vertex and all slices in one vocabulary. -/
abbrev prefixStep (S : ℕ → SchemeData L) (D : StructureOn L (Option X)) (i : Fin (k+2)) :=
  stepModel D (IndexedHost (WithEmpty S) (prefixReduct D) i)
    (LocalPoint (WithEmpty S i).desc (prefixReduct D))

variable [Fintype (PositiveSymbols L)]

def PrefixSteps (S : ℕ → SchemeData L) (k : ℕ) (K : Structures L) :
    Structures (StepSymbol L (outputNames S k)) := fun Y E =>
  ∃ (X : Type) (_ : Finite X) (D : StructureOn L (Option X)) (i : Fin (k+2)),
    PiecesOf K _ D ∧ Selected S (prefixReduct D) i ∧
    (⟨Y,E⟩ : Σ Y, StructureOn (StepSymbol L (outputNames S k)) Y) = ⟨_,prefixStep S D i⟩

theorem prefix_steps_finite (Y E) (g : PrefixSteps S k K Y E) : Finite Y := by
  obtain ⟨X,_,D,i,_,_,h⟩ := g
  cases h
  let _ := finite_host (WithEmpty S i).desc (prefixReduct D)
  infer_instance

theorem selected_sort {D : StructureOn L X} {i : ℕ} (t : Selected S D i)
    (nt : Nontrivial X) : Interp D (SortCheck (WithEmpty S i).desc) Empty.elim := by
  rcases t with ⟨u,_⟩|⟨_,j,m,rfl⟩
  · exact (u.false (Classical.arbitrary X)).elim
  exact m.1.1

variable [∀ n, Countable (L n)] [Finite (L 0)]

theorem prefix_steps_stable (S : ℕ → SchemeData L) (k : ℕ)
    (fin : ∀ X D, K X D → Finite X) (low : SingletonBounds K) :
    SingletonBounds (PrefixSteps S k K) := by
  let _ : Finite (outputNames S k) := palette_finite (WithEmpty S) (k+1)
  intro P _ p
  choose n h using fun i : Fin (k+2) =>
    fixed_step_bound (WithEmpty S i).desc _ (pieces_stable fin low) p
  refine ⟨univ.sup n,?_⟩
  rintro Y E ⟨X,_,D,i,m,t,e⟩
  cases e
  intro M lad
  exact h i X D m (selected_sort t) (IndexedHost (WithEmpty S) (prefixReduct D) i)
    rfl M (truncate_ladder (le_sup (mem_univ i)) lad)

theorem joint_prefixes (S : ℕ → SchemeData L) (k : ℕ)
    (fin : ∀ X D, K X D → Finite X) (low : HalfStable K) :
    HalfStable (PrefixSteps S k K) :=
  bounds_to_half (prefix_steps_stable S k fin (half_to_bounds fin low))

theorem recursive_input {a : ℕ} [Finite (Σ n, L n)] (b : 3 ≤ a)
    (arity : ∀ n, L n → n ≤ a) (fin : ∀ X D, K X D → Finite X) (low : HalfStable K)
    (ok : CommonDecoder S k (PiecesOf K)) :
    (∀ n, StepSymbol L (outputNames S k) n → n ≤ a-1) ∧
      Finite (Σ n, StepSymbol L (outputNames S k) n) ∧
      HalfStable (PrefixSteps S k K) ∧
      ∀ (X : Type) [Finite X] (D : StructureOn L (Option X)), PiecesOf K _ D →
        ∃ i : Fin (k+2), DecodedAt S k (prefixReduct D) i ∧
          (∀ j, Selected S (prefixReduct D) j → i.val = j) ∧
          PrefixSteps S k K _ (prefixStep S D i) := by
  let _ : Finite (outputNames S k) := ok.1
  refine ⟨fun n r => Nat.le_sub_one_of_lt (step_arity b arity r),step_finite,
    joint_prefixes S k fin low,?_⟩
  intro X _ D m
  obtain ⟨i,z,_,u⟩ := ok.2.2.2 _ _ (smaller_piece m)
  exact ⟨i,z,u,X,inferInstance,D,i,m,z.1,rfl⟩

end
end SparseFO
