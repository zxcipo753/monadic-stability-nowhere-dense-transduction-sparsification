module
public import SparseFO.PanelKernels

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable {s : BuiltPanel D} {A : ∀ o, StructureOn L (X o)}
    {c : PanelCodes s} {P : SortBook L (IndexTag s) (PadWidth c)}

variable (h : BookFit A c P)

def NodeAt (o : Ω) (x : QNode P (A o)) : UniverseAt (X o) :=
  (h.live o x.1 _ (code_onto P x).choose_spec.choose).choose

theorem node_at {o : Ω} {i a x} (t : PresentsNode P (A o) i a x) :
    PadReads c o i a (NodeAt h o x) := by
  obtain ⟨ha,rfl⟩ := t
  let z := QMk P (A o) i a ha
  have u := (code_onto P z).choose_spec
  have v : PadReads c o i (code_onto P z).choose (NodeAt h o z) :=
    (h.live o z.1 _ u.choose).choose_spec
  obtain ⟨y,e⟩ := h.live o _ _ ha
  have eq := congrArg (fun w : QNode P (A o) => w.2.val) u.choose_spec
  have w := (fit_rows h o i _ _ _ _ u.choose ha v e).mp eq
  change PadReads c o i a (NodeAt h o z)
  rwa [w]

theorem node_tag (o : Ω) (x : QNode P (A o)) :
    InsideTag (D o) (LabelAt s.1 x.1).val (NodeAt h o x) :=
  (c x.1).typed o _ _ (node_at h (code_onto P x).choose_spec)

theorem node_eq {o : Ω} {x y : QNode P (A o)} (t : x.1 = y.1)
    (u : NodeAt h o x = NodeAt h o y) : x = y := by
  rcases x with ⟨i,_,a,ha,rfl⟩
  rcases y with ⟨j,_,b,hb,rfl⟩
  change i = j at t
  cases t
  have r := node_at h (i := i) (a := a) (x := QMk P (A o) i a ha) ⟨ha,rfl⟩
  have l := node_at h (i := i) (a := b) (x := QMk P (A o) i b hb) ⟨hb,rfl⟩
  have eq := (fit_rows h _ _ _ _ _ _ ha hb r l).mpr u
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext eq))

theorem node_original (o : Ω) (x : X o) : NodeAt h o (QReal P (A o) x) = Sum.inl x :=
  (h.ground o x _).mp (node_at h (i := P.real) (a := fun _ => x) ⟨real_code _ _ _,rfl⟩)

theorem node_onto [∀ o, Nonempty (X o)]
    (ground : (LabelAt s.1 P.real).val = GroundTag L)
    (truth : ∀ o x, InsideTag (D o) (GroundTag L) x ↔ ∃ y, x = .inl y) (o : Ω) (i : IndexTag s) (x)
    (e : InsideTag (D o) (LabelAt s.1 i).val x) :
    ∃ z : QNode P (A o), z.1 = i ∧ NodeAt h o z = x := by
  obtain ⟨a,t⟩ := pad_onto c o i x e
  by_cases u : i = P.real
  · subst i
    rw [ground] at e
    obtain ⟨y,rfl⟩ := (truth _ _).mp e
    exact ⟨QReal P _ y,rfl,node_original h o y⟩
  have w := h.other o i a x u t
  exact ⟨QMk P _ i a w,rfl,(c i).single o _ _ _ (node_at h ⟨w,rfl⟩) t⟩

end
end SparseFO
