module
public import SparseFO.PanelWires

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} {A : Bare L Unit → Prop} {X I J : Type}
  {D : StructureOn L X} {s : Panel K A} {n : ℕ}
variable {U B : Type} {J' R : ℕ → Type} {u : Bare L Unit} {O : X → X → Prop}
  {r : ∀ n, J' n → Bare L (Fin n)} {C : TreeFamily L}

def NamedReader (i : IndexTag s) (p : ∀ n, J' n → PublicText s n) :
    CopyScheme (LineLang (WireLang (StoredEdge s))) (LineLang J') (PublicName s) 1 where
  domain _ := .mark (.inl i) ()
  rel n j _ := Sum.elim (fun a => WireQuery (p n a)) (fun k =>
    .atom (k := 2) (.inr (0,1)) (Fin.cases k.1 (fun _ => k.2))) j

def FiniteTags (C : TreeFamily L) (A : Bare L Unit → Prop) :=
  ∀ X D O, C X D O → ∀ p, A p → Finite (PanelReal D p)

theorem named_output (sub : ∀ X D O, C X D O → K X D) (fin : FiniteTags C A)
    {i : IndexTag s} (eq : (LabelAt s.1 i).val = u)
    {p : ∀ n, J' n → PublicText s n}
    (read : ∀ n j X D, K X D → ∀ v : Fin n → NamedPoint s D,
      (∀ t, InsideTag D u (ForgetName (v t))) →
      (Sat (TaggedFacts s D) (p n j) v ↔ Interp D (r n j) (ForgetName ∘ v))) :
    ContainsCopy (NamedReader i p) (WireClass (NamedSource C s i)) (RealJoint C u r) := by
  rintro Y F ⟨X,D,O,m,e⟩
  cases e
  let _ := named_finite s D (fin X D O m)
  let f : PanelReal D u → Fin 1 × NamedPoint s D := fun x => (0,RealPort i eq x)
  refine ⟨_,_,⟨_,_,⟨X,D,O,m,rfl⟩,rfl⟩,FactColors (TaggedFacts s D),f,
    fun _ _ a => Subtype.ext (congrArg (fun z : Fin 1 × NamedPoint s D => z.2.val.2) a),?_,?_⟩
  · intro j z
    let _ := Fintype.ofFinite (NamedPoint s D)
    constructor
    · intro h
      have t : z.val.1 = i := (mem_filter.mp h).2
      have inz : InsideTag D u z.val.2 := by
        rw [← eq,← t]
        exact z.property
      exact ⟨⟨_,inz⟩,Prod.ext (Subsingleton.elim _ _) (Subtype.ext (Prod.ext t.symm rfl))⟩
    rintro ⟨x,a⟩
    exact mem_filter.mpr ⟨mem_univ _,congrArg (fun z : Fin 1 × NamedPoint s D => z.2.val.1) a.symm⟩
  rintro n (j|⟨y,z⟩) v
  · exact (wire_query (TaggedFacts s D) (OnNamed i O) (p n j) (RealPort i eq ∘ v)).trans
      (read n j X D (sub _ _ _ m) _ (fun t => (v t).property))
  exact ⟨fun a => a.2.2,fun a => ⟨rfl,rfl,a⟩⟩

theorem ordered_panel [∀ n, Countable (L n)] (low : SingletonBounds K) (closed : LimitClosed K)
    (form : SortFormation K A) (sub : ∀ X D O, C X D O → K X D) (fin : FiniteTags C A)
    (real : A u) [Finite (Σ n, J' n)] (pos : ∀ n, J' n → 0 < n)
    (r : ∀ n, J' n → Bare L (Fin n)) :
    ∃ (s : Panel K A) (i : IndexTag s), (LabelAt s.1 i).val = u ∧
      ∃ p, ContainsCopy (NamedReader i p) (WireClass (NamedSource C s i)) (RealJoint C u r) := by
  have t := eventually_all.mpr fun j : (Σ n, J' n) =>
    panel_request low closed form (fun _ => u) (r j.1 j.2) (pos _ j.2) (fun _ => real)
  obtain ⟨s,hs,h⟩ := (t.and (eventually_ge_atTop (({⟨u,real⟩},∅,∅) : Panel K A))).exists
  obtain ⟨i,a⟩ := label_at (h.1 (mem_singleton_self _))
  have eq : (LabelAt s.1 i).val = u := congrArg Subtype.val a
  choose p g using fun n j => (hs ⟨n,j⟩).2
  exact ⟨s,i,eq,p,named_output sub fin eq g⟩

end
end SparseFO

