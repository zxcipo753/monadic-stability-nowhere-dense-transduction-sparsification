module
public import SparseFO.RuleLimits

@[expose] public section
open Filter Function Finset
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {W X A : Type} [Finite A] {D : StructureOn L W}
    {E : StructureOn T X} {q : (A → W) → X} {r : X → W} {M : Set X}
    {p : SortCodes L T A}

def CodesPart (e : Presents p D E q r) (M : Set X) : RealPart D (r '' M) E M where
  read := r
  surj := by
    intro w
    obtain ⟨v,h⟩ := e.up.onto w
    exact ⟨v (),h⟩
  base := fun x h => ⟨x,h,rfl⟩
  test := by
    intro I _ R h
    have b : ∀ x ∈ r '' M, ∃ a : Unit → X, InBase M a ∧ r (a ()) = x := by
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨Point y,fun _ => hy,rfl⟩
    exact over_pre (codes_over e.up b h) Prod.fst

omit [Finite A] in
theorem codes_elementary (e : Presents p D E q r) (el : ElementaryBase E M) :
    ElementaryBase D (r '' M) := by
  rintro I _ R h ⟨a,ha⟩
  choose v hv using fun i => (CodesPart e M).surj (a i)
  obtain ⟨w,hw,t⟩ := el I _ ((CodesPart e M).test h) ⟨v,(show _ ∘ v = a from funext hv) ▸ ha⟩
  exact ⟨_,fun i => (CodesPart e M).base _ (hw i),t⟩

def CodesChart (e : Presents p D E q r) (M : Set X) : Chart D (r '' M) X where
  slot := A
  read := q
  onto := e.down.onto
  kernel := codes_kernel e.down _

theorem codes_resident (e : Presents p D E q r) (el : ElementaryBase E M) :
    Resident (CodesChart e M) = M := by
  ext x
  change (∃ a : A → W, InBase (r '' M) a ∧ q a = x) ↔ x ∈ M
  constructor
  · rintro ⟨a,ha,rfl⟩
    change ∀ i, ∃ x ∈ M, r x = a i at ha
    choose v hv he using ha
    have t := over_fix (bare_over E p.graph M) Sum.swap (a := v) hv
    have step (b : Unit → X) : Interp E p.graph (Sum.elim v b ∘ Sum.swap) ↔ b () = q a := by
      have eq : Sum.elim v b ∘ Sum.swap = Sum.elim (Point (b ())) v := by
        funext i; cases i <;> rfl
      rw [eq,e.graph,show r ∘ v = a from funext he]
    obtain ⟨b,hb,h⟩ := el _ _ (over_congr t step) ⟨Point (q a),rfl⟩
    exact h ▸ hb ()
  intro hx
  obtain ⟨a,ha⟩ := e.down.onto x
  choose v hv using fun i => (CodesPart e M).surj (a i)
  have t := over_fix (bare_over E p.graph M) id (a := Point x) (fun _ => hx)
  have step (b : A → X) : Interp E p.graph (Sum.elim (Point x) b ∘ id) ↔
      x = q (r ∘ b) := e.graph _ _
  obtain ⟨b,hb,h⟩ := el _ _ (over_congr t step)
    ⟨v,by rw [show r ∘ v = a from funext hv,ha]⟩
  exact ⟨r ∘ b,fun i => ⟨_,hb i,rfl⟩,h.symm⟩

theorem reads_codes (e : Presents p D E q r) (M : Set X) :
    ReadsFull E (CodesChart e M) := by
  intro I _ R h
  have base : ∀ x ∈ Resident (CodesChart e M), ∃ a, InBase (r '' M) a ∧ q a = x :=
    fun _ t => t
  exact over_pre (codes_over e.down base h) (fun z => (⟨z.1,z.2⟩ : Σ _ : I, A))

theorem codes_interpreted (e : Presents p D E q r) (el : ElementaryBase E M)
    (good : ∀ x, ∃ a, ByRule E q a x) :
    Nonempty (InterpretedBase E M (CodesChart e M)) := by
  refine ⟨CodesPart e M,?_,codes_resident e el,?_,?_⟩
  · apply over_congr (bare_over E p.graph M)
    intro v
    have eq : v = Sum.elim (Point (v (.inl ()))) (v ∘ Sum.inr) := by
      funext i; cases i <;> rfl
    exact (iff_of_eq (congrArg (Interp E p.graph) eq)).trans (e.graph _ _)
  · intro x
    obtain ⟨a,h⟩ := good x
    exact rules_allowed (reads_codes e M) x a h
  intro I _ R h
  exact reads_codes e M (R := R) (by rwa [codes_resident e el])

end SparseFO
