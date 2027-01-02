module
public import SparseFO.Indexing

@[expose] public section
open Filter
open scoped Classical
namespace SparseFO

abbrev Blocks := ℕ ⊕ₗ ℕ
def Early (n : ℕ) : Blocks := toLex (Sum.inl n)
def Late (n : ℕ) : Blocks := toLex (Sum.inr n)

variable {K : Type} {k n m : ℕ} {T : ℕ → Option FormulaCode}
  {len : K → ℕ} {req : K → FormulaCode}

def FlattenRows {X : Type} (v : Fin n → Fin k → X) :=
  List.ofFn (fun i => List.ofFn (v i)) |>.flatten

theorem flatten_map {X Y : Type} (v : Fin n → Fin k → X) (g : X → Y) :
    (FlattenRows v).map g = FlattenRows (fun i => g ∘ v i) := by
  simp only [FlattenRows,List.map_flatten,List.map_ofFn,Function.comp_def]

structure ListModel (T : ℕ → Option FormulaCode) (k : ℕ) (len : K → ℕ)
    (req : K → FormulaCode) (a : StageOf K) where
  dom : Type
  model : CountModel dom
  theory : ∀ i p, T i = some p → CodeSat model p []
  row : Fin a.2 → Fin k → dom
  schemes : ∀ j ∈ a.1, ∀ f : Fin (len j) → Fin a.2, StrictMono f →
    CodeSat model (req j) (FlattenRows (row ∘ f))

abbrev Models (T : ℕ → Option FormulaCode) (k : ℕ) (len : K → ℕ) (req : K → FormulaCode) :=
  ∀ a, ListModel T k len req a

variable (D : Models T k len req) (u : Ultrafilter (Placement K Blocks))

abbrev AtPlace (w : Placement K Blocks) := (D w.stage).dom
abbrev Ambient := Ultra u (AtPlace D)
abbrev Lifted := ∀ w, AtPlace D w
abbrev Factors (w : Placement K Blocks) := (D w.stage).model
noncomputable def SequenceModel : CountModel (Ambient D u) := UltraModel u (Factors D)
def AtIndex (x : Blocks) (i : Fin k) : Lifted D :=
  fun w => (D w.stage).row (w.pos x) i
def SequenceEntry (x : Blocks) (i : Fin k) : Ambient D u := LiftPoint u (AtIndex D x i)

theorem still_models (i : ℕ) (p : FormulaCode) (h : T i = some p) :
    CodeSat (SequenceModel D u) p [] :=
  (ultra_truth u (Factors D) p []).mpr (Eventually.of_forall fun w => (D w.stage).theory i p h)

theorem evaluate_list (p : FormulaCode) (f : Fin n → Blocks) :
    CodeSat (SequenceModel D u) p (FlattenRows (SequenceEntry D u ∘ f)) ↔
      Mean u (fun w => CodeSat (D w.stage).model p (FlattenRows ((D w.stage).row ∘ w.pos ∘ f))) := by
  have h := ultra_truth u (Factors D) p (FlattenRows (AtIndex D ∘ f))
  simp only [Fiber,flatten_map] at h
  exact h

theorem extracted_schemes (law : IndexLaw u) (j : K) (f : Fin (len j) → Blocks)
    (hf : StrictMono f) :
    CodeSat (SequenceModel D u) (req j) (FlattenRows (SequenceEntry D u ∘ f)) := by
  rw [evaluate_list]
  exact (Filter.Eventually.and (law.contains j) (law.order f hf)).mono
    fun w h => (D w.stage).schemes j h.1 _ h.2

theorem indiscernible (law : IndexLaw u) (f g : Fin n → Blocks)
    (hf : StrictMono f) (hg : StrictMono g) (p : FormulaCode) :
    CodeSat (SequenceModel D u) p (FlattenRows (SequenceEntry D u ∘ f)) ↔
    CodeSat (SequenceModel D u) p (FlattenRows (SequenceEntry D u ∘ g)) := by
  rw [evaluate_list,evaluate_list]
  exact law.same f g hf hg (fun a t => CodeSat (D a).model p (FlattenRows ((D a).row ∘ t)))

def History (n : ℕ) (w : Placement K Blocks) : Fin n → Fin w.stage.2 :=
  fun i => w.pos (Early i.val)

def PrefixOnly (x : Lifted D) :=
  ∃ n, ∃ f : ∀ a : StageOf K, (Fin n → Fin a.2) → (D a).dom,
    ∀ w, x w = f w.stage (History n w)

theorem list_history (v : List (Lifted D)) (h : ∀ x ∈ v, PrefixOnly D x) :
    ∃ n, ∃ f : ∀ a : StageOf K, (Fin n → Fin a.2) → List (D a).dom,
      ∀ w, Fiber v w = f w.stage (History n w) := by
  induction v with
  | nil => exact ⟨0,fun _ _ => [],fun _ => rfl⟩
  | cons x v ih =>
    obtain ⟨n,f,hf⟩ := h x (List.mem_cons_self ..)
    obtain ⟨m,g,hg⟩ := ih (fun _ hv => h _ (List.mem_cons_of_mem _ hv))
    exact ⟨n+m,fun a w => f a (w ∘ Fin.castAdd m) ::
      g a (w ∘ Fin.castLE (Nat.le_add_left m n)),fun w => congrArg₂ List.cons (hf w) (hg w)⟩

/-- Terms with any finite number of outputs at a row. A term in a
primitive symbol, or a composition thereof, acts pointwise. -/
abbrev RowMap (D : Models T k len req) (m : ℕ) :=
  ∀ a : StageOf K, (Fin k → (D a).dom) → Fin m → (D a).dom

def AtRow (f : RowMap D m) (x : Blocks) (i : Fin m) : Lifted D :=
  fun w => f w.stage ((D w.stage).row (w.pos x)) i

def RowValues (f : RowMap D m) (x : Blocks) :=
  List.ofFn (fun i => LiftPoint u (AtRow D f x i))

/-- Smallest family of representatives closed under the original functions
and a choice of witnesses, also containing the prescribed early terms. -/
def Generated (extra : Set (Lifted D)) (x : Lifted D) :=
  ∀ S : Set (Lifted D), extra ⊆ S →
    (∀ n i, AtIndex D (Early n) i ∈ S) →
    (fun w => (Factors D w).point) ∈ S →
    (∀ (f : FunctionName) (v : List (Lifted D)), (∀ y ∈ v, y ∈ S) →
      (fun w => Sum.elim (Factors D w).func (WitnessValue (Factors D w)) f (Fiber v w)) ∈ S) →
    x ∈ S

def FirstHull (extra : Set (Lifted D)) : Set (Ambient D u) :=
  {z | ∃ x, Generated D extra x ∧ LiftPoint u x = z}

theorem early_in_hull (extra : Set (Lifted D)) (j : ℕ) (i : Fin k) :
    SequenceEntry D u (Early j) i ∈ FirstHull D u extra :=
  ⟨_,fun _ _ a _ _ => a _ _,rfl⟩

theorem generated_history {extra : Set (Lifted D)} (h : ∀ x ∈ extra, PrefixOnly D x)
    {x : Lifted D} (hx : Generated D extra x) : PrefixOnly D x := by
  refine hx {z | PrefixOnly D z} (fun _ => h _) ?_ ⟨0,fun a _ => (D a).model.point,fun _ => rfl⟩ ?_
  · intro j i
    exact ⟨j+1,fun a w => (D a).row (w (Fin.last j)) i,fun _ => rfl⟩
  intro f v hv
  obtain ⟨n,g,hg⟩ := list_history D v hv
  exact ⟨n,fun a t => Sum.elim (D a).model.func (WitnessValue (D a).model) f (g a t),
    fun w => congrArg (Sum.elim (Factors D w).func (WitnessValue (Factors D w)) f) (hg w)⟩

theorem hull_list (extra : Set (Lifted D)) (v : List (Ambient D u))
    (h : ∀ x ∈ v, x ∈ FirstHull D u extra) :
    ∃ a : List (Lifted D), (∀ x ∈ a, Generated D extra x) ∧ a.map (LiftPoint u) = v := by
  induction v with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons x v ih =>
    obtain ⟨a,ha,rfl⟩ := h x (List.mem_cons_self ..)
    obtain ⟨b,hb,rfl⟩ := ih (fun _ hv => h _ (List.mem_cons_of_mem _ hv))
    exact ⟨a::b,fun z hz => (List.mem_cons.mp hz).elim (fun e => e.symm ▸ ha) (hb z),rfl⟩

def ElementaryPart {X : Type} (D : CountModel X) (S : Set X) :=
  D.point ∈ S ∧ ∀ v : List X, (∀ x ∈ v, x ∈ S) →
    (∀ f, D.func f v ∈ S) ∧
    ∀ p, CodeSat D (.ex p) v → ∃ x ∈ S, CodeSat D p (x :: v)

theorem hull_elementary (extra : Set (Lifted D)) :
    ElementaryPart (SequenceModel D u) (FirstHull D u extra) := by
  refine ⟨⟨_,fun _ _ _ h _ => h,rfl⟩,fun v hv => ?_⟩
  obtain ⟨a,ha,rfl⟩ := hull_list D u extra v hv
  have close (f : FunctionName) :
      Generated D extra (fun w => Sum.elim (Factors D w).func (WitnessValue (Factors D w))
        f (Fiber a w)) :=
    fun S sub inc pt c => c f a (fun z hz => ha z hz S sub inc pt c)
  constructor
  · exact fun f => ⟨_,close (.inl f),(ultra_fun u (Factors D) f a).symm⟩
  intro p e
  let x := fun w => WitnessValue (Factors D w) p (Fiber a w)
  refine ⟨LiftPoint u x,⟨_,close (.inr p),rfl⟩,?_⟩
  apply (ultra_truth u (Factors D) p (x :: a)).mpr
  exact Filter.Eventually.mono ((ultra_truth u (Factors D) (.ex p) a).mp e)
    fun w hw => (witness_value _ _ _).mp hw

end SparseFO
