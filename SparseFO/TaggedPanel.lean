module
public import SparseFO.RecursiveReading

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} {A : Bare L Unit → Prop} {X I J : Type}
  {D : StructureOn L X} {s : Panel K A} {n : ℕ}

abbrev IndexTag (s : Panel K A) := NumAt s.1
abbrev PublicName (s : Panel K A) := IndexTag s ⊕ Lamps s
abbrev StoredEdge (s : Panel K A) := Option (PanelLinks s)
abbrev PublicText (s : Panel K A) := Sentence (PublicName s) (StoredEdge s) Empty

def MemberOf (s : Panel K A) (D : StructureOn L X) (i : IndexTag s) (x : X) :=
  InsideTag D (LabelAt s.1 i).val x

abbrev NamedPoint (s : Panel K A) (D : StructureOn L X) :=
  {p : IndexTag s × X // MemberOf s D p.1 p.2}

def ForgetName (z : NamedPoint s D) : X := z.val.2

def StoredFormula (s : Panel K A) : StoredEdge s → Bare L TwoRoles
  | none => .eq (.inl ()) (.inr ())
  | some b => (LabelAt s.2.2 b).val

def TaggedFacts (s : Panel K A) (D : StructureOn L X) :
    Facts (PublicName s) (StoredEdge s) Empty (NamedPoint s D) where
  unary a z := Sum.elim (fun i => z.val.1 = i)
    (fun i => InsideTag D (LabelAt s.2.1 i) (ForgetName z)) a
  binary b z w := Interp D (StoredFormula s b) (AtTwo (ForgetName z) (ForgetName w))
  bit := Empty.elim

def TagReader {s : Panel K A} : {n : ℕ} → PanelText s n → PublicText s n
  | _,.eq i j => .binary none i j
  | _,.unary u i => .unary (.inr u) i
  | _,.binary b i j => .binary (some b) i j
  | _,.bit z => z.elim
  | _,.neg p => .neg (TagReader p)
  | _,.conj p q => .conj (TagReader p) (TagReader q)
  | _,.ex p => .ex (TagReader p)

theorem named_range (s : Panel K A) (D : StructureOn L X) (x : X) :
    InsideTag D (PanelView s).dom x ↔ ∃ z : NamedPoint s D, ForgetName z = x := by
  refine (any_test _ D (Point x)).trans ⟨?_,?_⟩
  · rintro ⟨i,h⟩
    exact ⟨⟨(i,x),h⟩,rfl⟩
  rintro ⟨z,rfl⟩
  exact ⟨z.val.1,z.property⟩

theorem tagged_truth (p : PanelText s n) (a : Fin n → NamedPoint s D) :
    Sat (TaggedFacts s D) (TagReader p) a ↔ AtPanel s D p (ForgetName ∘ a) := by
  induction p with
  | eq i j => exact Iff.rfl
  | unary u i => exact (panel_unary s D (ForgetName ∘ a) u i).symm
  | binary b i j => exact (panel_binary s D (ForgetName ∘ a) b i j).symm
  | bit z => exact z.elim
  | neg _ ih => exact not_congr (ih _)
  | conj _ _ ih jh => exact and_congr (ih _) (jh _)
  | @ex n p ih =>
    have t (z : NamedPoint s D) :
        ForgetName ∘ (Fin.cons z a : Fin (n+1) → NamedPoint s D) =
        Fin.cons (ForgetName z) (ForgetName ∘ a) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [TagReader,Sat,panel_ex]
    constructor
    · rintro ⟨z,h⟩
      exact ⟨_,(named_range _ _ _).mpr ⟨z,rfl⟩,t z ▸ (ih _).mp h⟩
    rintro ⟨x,m,h⟩
    obtain ⟨z,rfl⟩ := (named_range _ _ _).mp m
    exact ⟨z,(ih _).mpr (by rw [t]; exact h)⟩

end
end SparseFO
