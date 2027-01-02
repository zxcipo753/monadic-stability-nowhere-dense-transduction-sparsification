module
public import SparseFO.IssuedTables

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable {s : BuiltPanel D} {A : ∀ o, StructureOn L (X o)}
    {c : PanelCodes s} {P : SortBook L (IndexTag s) (PadWidth c)}

variable {h : BookFit A c P} {V : Type} [Finite V] {i : IndexTag s}
    {t : V → IndexTag s} {p : Bare (PoolLang L) (V ⊕ Unit)} {f : PadTable c (V ⊕ Unit)}

def NodesOnto (h : BookFit A c P) := ∀ o i x, InsideTag (D o) (LabelAt s.1 i).val x →
    ∃ z : QNode P (A o), z.1 = i ∧ NodeAt h o z = x

theorem supply_typed (r : SupplyRule h i t p f) (o : Ω) :
    Interp (A o) (TypedTable P f (Sum.elim t (Point i))) Empty.elim :=
  (typed_table _ _ _ _).mpr ⟨r.1 o,fun v e j => congrFun ((r.2 o v).mp e).1 j⟩

theorem supply_graph (r : SupplyRule h i t p f) (o : Ω) (a x) :
    Feeds (QLift P f) (A o) a x ↔
      (∀ j, (a j).1 = t j) ∧ x.1 = i ∧ RuleGraph (D o) p (NodeAt h o ∘ a) (NodeAt h o x) := by
  have e : NodeAt h o ∘ Sum.elim a (Point x) = Sum.elim (NodeAt h o ∘ a) (Point (NodeAt h o x)) :=
    by funext j; cases j <;> rfl
  unfold Feeds
  simp only [r.2,e]
  constructor
  · rintro ⟨q,g⟩
    exact ⟨fun j => congrFun q (.inl j),congrFun q (.inr ()),g⟩
  rintro ⟨l,u,g⟩
  refine ⟨?_,g⟩
  funext j; cases j with
  | inl j => exact l j
  | inr => exact u

theorem supply_total (onto : NodesOnto h) (r : SupplyRule h i t p f)
    (m : TableSupply D (LabelAt s.1 i).val (fun j => (LabelAt s.1 (t j)).val) p) (o : Ω) :
    Supplied (QLift P f) i t (A o) := by
  intro x hx
  have q := node_tag h o x
  rw [hx] at q
  obtain ⟨a,g,k⟩ := m _ _ q
  choose v e u using fun j => onto o (t j) _ (g j)
  exact ⟨v,e,(supply_graph r o v x).mpr ⟨e,hx,by rw [show NodeAt h o ∘ v = a from funext u]; exact k⟩⟩

abbrev ShelfLevel (s : BuiltPanel D) (i : IndexTag s) := RecipeLevel (LabelAt s.1 i)

theorem supply_many [Encodable (Σ n, L n)] (onto : NodesOnto h) (pull : RealPull A D)
    {k z : ℕ} {l : IndexTag s} (g : Bare (PoolLang L) (Fin k ⊕ Unit))
    (lt : ShelfLevel s l < ShelfLevel s i) (pos : 0 < z) (sz : 2*z ≤ k+1)
    (m : TableSupply D (LabelAt s.1 i).val (fun _ => (LabelAt s.1 l).val) g)
    (recov : ∀ o, Recovered z (RuleGraph (D o) g)) :
    ∃ e : SortEntry P (ShelfLevel s) i, PrintedEntry e ∧ ∀ o, Interp (A o) (EntryCheck e) Empty.elim := by
  obtain ⟨w,pr,u⟩ := issue_rule h pull i (fun _ => l) g
  refine ⟨.many l k z w lt pos sz,many_entry _ _ _ _ _ _ _ _ _ _ pr,fun o => ⟨supply_typed u o,
    (list_tests _ _ _ _ _).mpr ⟨supply_total onto u m o,?_⟩⟩⟩
  intro a ha v b x y f d e
  obtain ⟨_,ex,hx⟩ := (supply_graph u _ _ _).mp f
  obtain ⟨_,ey,hy⟩ := (supply_graph u _ _ _).mp d
  exact node_eq h (ex.trans ey.symm)
    (recov o a ha _ _ _ _ hx hy (fun j hj => congrArg (NodeAt h o) (e j hj)))

end
end SparseFO
