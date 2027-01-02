module
public import SparseFO.FirstCodes
public import SparseFO.Predictor

@[expose] public section
open Function
namespace SparseFO
variable {L : ℕ → Type} {V X : Type} {D : StructureOn L X} {w : ℕ}

abbrev Slots (w : ℕ) := Fin (w+1)

def ProductBook (L : ℕ → Type) (w : ℕ) : SortBook L (Slots w) (Slots w) where
  real := 0
  first := 0
  domain i := .allOf fun j : {j : Slots w // i < j} => .eq j.val 0
  kernel _ := .allOf fun j => .eq (.inl j) (.inr j)

abbrev ProductNode (w : ℕ) (D : StructureOn L X) := QNode (ProductBook L w) D

theorem product_live (D : StructureOn L X) (i : Slots w) (a : Slots w → X) :
    LiveCode (ProductBook L w) D i a ↔ ∀ j, i < j → a j = a 0 := by
  unfold LiveCode QDom
  change Interp D (if i = 0 then _ else _) _ ↔ _
  split
  · subst i
    refine ⟨fun h j _ => h j,fun h j => ?_⟩
    by_cases e : j = 0
    · exact congrArg a e
    exact h j (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm e))
  exact ⟨fun h j t => h ⟨j,t⟩,fun h j => h _ j.property⟩

theorem product_kernel {i : Slots w} {a b : Slots w → X}
    (u : LiveCode (ProductBook L w) D i a) (v : LiveCode (ProductBook L w) D i b) :
    Interp D (QKernel (ProductBook L w) i) (Sum.elim a b) ↔ a = b := by
  unfold QKernel
  change Interp D (if i = 0 then _ else _) _ ↔ _
  split
  · subst i
    constructor
    · intro e
      funext j
      by_cases g : j = 0
      · subst j; exact e
      exact ((product_live D 0 a).mp u j (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm g))).trans
        ((show a 0 = b 0 from e).trans ((product_live D 0 b).mp v j (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm g))).symm)
    rintro rfl; exact rfl
  exact ⟨fun e => funext e,fun e => congrFun e⟩

theorem product_rows {i : Slots w} {a b : Slots w → X}
    (u : LiveCode (ProductBook L w) D i a) (v : LiveCode (ProductBook L w) D i b) :
    CodeRow (ProductBook L w) D i a = CodeRow (ProductBook L w) D i b ↔ a = b := by
  refine ⟨fun e => ?_,congrArg _⟩
  have t : CodeRow (ProductBook L w) D i a b := e.symm ▸
    (show CodeRow (ProductBook L w) D i b b from ⟨v,(product_kernel v v).mpr rfl⟩)
  exact (product_kernel u v).mp t.2

theorem product_valid (D : StructureOn L X) (w : ℕ) :
    ValidKernels (ProductBook L w) D :=
  fun _ _ _ u v => (product_kernel u v).trans (product_rows u v).symm

noncomputable def Contents (x : ProductNode w D) : Slots w → X :=
  (code_onto (ProductBook L w) x).choose

theorem product_contents {i : Slots w} {a : Slots w → X} {x : ProductNode w D}
    (p : PresentsNode (ProductBook L w) D i a x) : Contents x = a := by
  obtain ⟨h,rfl⟩ := p
  let z := QMk (ProductBook L w) D i a h
  have g : PresentsNode (ProductBook L w) D i (Contents z) z :=
    (code_onto (ProductBook L w) z).choose_spec
  exact (product_rows g.choose h).mp (congrArg (fun t : ProductNode w D => t.2.val) g.choose_spec)

theorem contents_live (x : ProductNode w D) (j : Slots w) (g : x.1 < j) :
    Contents x j = Contents x 0 :=
  (product_live D x.1 (Contents x)).mp (code_onto (ProductBook L w) x).choose_spec.choose j g

theorem product_ext {x y : ProductNode w D} (tag : x.1 = y.1) (e : Contents x = Contents y) :
    x = y := by
  have p : PresentsNode (ProductBook L w) D x.1 (Contents x) x :=
    (code_onto (ProductBook L w) x).choose_spec
  rw [tag,e] at p
  exact code_single _ p (code_onto (ProductBook L w) y).choose_spec

theorem real_contents (w : ℕ) (D : StructureOn L X) (x : X) :
    Contents (QReal (ProductBook L w) D x) = fun _ => x :=
  product_contents (a := fun _ => x) (i := 0) ⟨real_code _ _ _,rfl⟩

theorem product_table [Finite V] (D : StructureOn L X) (f : RawTable L (Slots w) (Slots w) V) :
    InvariantTable (ProductBook L w) D f := by
  intro t a v h
  refine ⟨fun g => ⟨t,a,h,g⟩,?_⟩
  rintro ⟨s,b,j,q⟩
  have eq := (shows_tags j).trans (shows_tags h).symm
  have e : a = b := by
    funext z
    exact congrFun ((product_contents (h z.1)).symm.trans (product_contents (j z.1))) z.2
  rwa [eq,← e] at q

theorem product_eval [Finite V] (D : StructureOn L X) (f : RawTable L (Slots w) (Slots w) V)
    (v : V → ProductNode w D) :
    (QLift (ProductBook L w) f).run D v ↔
    Interp D (f (fun i => (v i).1)) (fun z => Contents (v z.1) z.2) :=
  (product_table D f _ _ _ (fun i => (code_onto (ProductBook L w) (v i)).choose_spec)).symm

end SparseFO
