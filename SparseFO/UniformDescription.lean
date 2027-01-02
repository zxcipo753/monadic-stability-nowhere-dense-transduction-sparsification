module
public import SparseFO.PanelTransport
public import SparseFO.WriteScheme

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable [∀ k, Countable (L k)] (A : ∀ o, StructureOn L (X o)) (j : ℕ → PoolJob)

variable [∀ o, Nonempty (X o)] [Fintype (PositiveSymbols L)] [Encodable (Σ n, L n)] [Encodable (PositiveSymbols L)]

theorem family_description (low : SingletonBounds (RealFamily A)) :
    ∃ G : SchemeData L, (∃ n, ParseScheme L n = some G) ∧ ∀ o, Interp (A o) (LocalOK G.desc) Empty.elim := by
  obtain ⟨j,fair⟩ := repeat_jobs
  let F := WholePool A j
  have pull : RealPull A F := whole_pull A j low
  obtain ⟨s,i,lab,cl,p,read⟩ := recipe_panel A j fair low
  obtain ⟨c,real⟩ := choose_panel_codes A j i lab
  obtain ⟨P,rfl,pr,h⟩ := fit_book pull i real
  have onto : NodesOnto h := node_onto h lab (ground_tag A j)
  choose step wr e using certify_entry onto pull lab cl
  choose colors wc hcol using fun a : Lamps s => issue_free h pull (LabelAt s.2.1 a)
  choose pairs wp hpair using fun b : StoredEdge s => issue_free h pull (StoredFormula s b)
  obtain ⟨m,ban⟩ := tagged_bounds s
  let T : Description L (IndexTag s) (PadWidth c) (Lamps s) (StoredEdge s) :=
    ⟨P,ShelfLevel s,step,colors,pairs,fun _ => m+1,fun _ => Nat.succ_pos _,p⟩
  let G : SchemeData L := {tags := IndexTag s, slots := PadWidth c, marks := Lamps s, labels := StoredEdge s, desc := T}
  refine ⟨G,write_scheme P _ step colors pairs m p pr wr wc wp,fun o => (local_ok T _).mpr ?_⟩
  have one (a x) : (QFacts T (A o)).unary a x ↔
      (TaggedFacts s (F o)).unary a (AsNamed h o x) := by
    cases a with
    | inl => exact Iff.rfl
    | inr a => exact (hcol a).2 o (Point x)
  have two (b x y) : (QFacts T (A o)).binary b x y ↔
      (TaggedFacts s (F o)).binary b (AsNamed h o x) (AsNamed h o y) := by
    apply ((hpair b).2 o (AtTwo x y)).trans
    have t : NodeAt h o ∘ AtTwo x y = AtTwo (NodeAt h o x) (NodeAt h o y) := by
      funext k; cases k <;> rfl
    exact iff_of_eq (congrArg (Interp (F o) (StoredFormula s b)) t)
  have bij := named_bijection h onto o
  refine ⟨fit_kernels h o,fun k => e k o,fun a => (hcol a).1 o,fun b => (hpair b).1 o,
    edge_transport bij.1 two (ban _ _ (theory_contains F o)),?_⟩
  intro n a v
  exact (facts_transport bij one two (p n a) (QReal P (A o) ∘ v)).trans
    (read n a o v _ (funext fun k => node_original h o (v k)))

omit [∀ o, Nonempty (X o)] in
theorem gamma_description (L : ℕ → Type) [∀ n, Countable (L n)] [Fintype (PositiveSymbols L)] [Encodable (Σ n, L n)] [Encodable (PositiveSymbols L)]
    (b : LadderBook L) :
    ∃ G : SchemeData L, (∃ n, ParseScheme L n = some G) ∧ ∀ X D, Gamma b X D → Interp D (LocalOK G.desc) Empty.elim := by
  let W := Σ X : Type, {D : StructureOn L X // Gamma b X D}
  let X : W → Type := Sigma.fst
  let E : ∀ o, StructureOn L (X o) := fun o => o.2.val
  have : ∀ o, Nonempty (X o) := fun o => o.2.property.1
  have low : SingletonBounds (RealFamily E) := by
    intro P _ p
    obtain ⟨m,t⟩ := gamma_bounds b P p
    refine ⟨m,?_⟩
    rintro _ _ ⟨o,e⟩
    cases e
    exact t _ _ o.2.property
  obtain ⟨G,pr,h⟩ := family_description E low
  exact ⟨G,pr,fun Y D m => h ⟨Y,D,m⟩⟩

end
end SparseFO
