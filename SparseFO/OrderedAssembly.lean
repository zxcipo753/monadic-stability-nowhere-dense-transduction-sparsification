module
public import SparseFO.PanelOutput

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} {A : Bare L Unit → Prop} {X I J : Type}
  {D : StructureOn L X} {s : Panel K A} {n : ℕ}
variable {U B : Type} {J' R : ℕ → Type} {u : Bare L Unit} {O : X → X → Prop}
  {r : ∀ n, J' n → Bare L (Fin n)} {C : TreeFamily L}

/-- Sufficient input data for the forward construction. The stability
and formation conditions concern the unordered full models. Dependence
is used only on finite tagged expansions carrying the real order. -/
theorem assemble_ordered [∀ n, Countable (L n)]
    (low : SingletonBounds K) (closed : LimitClosed K) (form : SortFormation K A)
    (sub : ∀ X D O, C X D O → K X D) (fin : FiniteTags C A)
    (order : ∀ X D O, C X D O → ForestOrder O)
    (real : A u) [Finite (Σ n, J' n)] (pos : ∀ n, J' n → 0 < n)
    (dep : ∀ (s : Panel K A) (i : IndexTag s), (LabelAt s.1 i).val = u →
      MonadicallyDependent (WireClass (NamedSource C s i)))
    {P : Type} [Finite P] {c : ℕ} (pc : 0 < c) {T : CopyScheme (LineLang J') R P c}
    {H : Structures R} (via : ContainsCopy T (RealJoint C u r) H) :
    SparseOrderCover H ∧ MatchingOrderCover H := by
  obtain ⟨s,i,eq,_,g⟩ := ordered_panel low closed form sub fin real pos r
  obtain ⟨d,h⟩ := tagged_bounds s
  have valid : ∀ Y G R, NamedSource C s i Y G R → Finite Y ∧ ForestOrder R := by
    rintro Y G R ⟨X,D,O,k,e⟩
    cases e
    exact ⟨named_finite s D (fin _ _ _ k),on_named_order i (order _ _ _ k)⟩
  have ban : ∀ Y G R, NamedSource C s i Y G R → ∀ b, ¬ RectangleOf (G b) d := by
    rintro Y G R ⟨X,D,O,k,e⟩
    cases e
    exact h _ _ (sub _ _ _ k)
  have cover := wires_to_sparse pc valid (dep s i eq) d ban (chain_cover g via)
  exact ⟨cover,sparse_to_matching cover⟩

end
end SparseFO

