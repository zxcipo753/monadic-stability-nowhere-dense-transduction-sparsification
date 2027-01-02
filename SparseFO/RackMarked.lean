module
public import SparseFO.RackGraphFrame

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {K : Structures L} {X P : Type} {k : ℕ}

/-- A numerical bound routine for tests with two arguments, with
finite dictionaries supplied by the code constructing each test. -/
abbrev WiredBounds (L : ℕ → Type) :=
  ∀ (P : Type) [Fintype P] [Encodable P] (f : RealFO L P Bool), Wiring f → ℕ

def Controls (K : Structures L) (b : WiredBounds L) :=
  ∀ (P : Type) [Fintype P] [Encodable P] (f : RealFO L P Bool) (w : Wiring f)
    (X : Type) [Finite X] (D : StructureOn L X), K _ D → ∀ M, ¬ Ladder (ReadEdge D f M) (b P f w + 1)

def colorPair (f : RealFO L P Bool) : Bare (ColorLang L P) TwoRoles :=
  .subst id (EndPair (.inl ()) (.inr ())) (NameColors id f)

theorem color_pair (D : StructureOn L X) (f : RealFO L P Bool) (M : P → Finset X)
    (x y : X) :
    AtPair (Colored D (fun t => M t)) (colorPair f) x y ↔ ReadEdge D f M x y := by
  have e : AtTwo x y ∘ EndPair (.inl ()) (.inr ()) = EndPair x y :=
    funext fun i => by cases i <;> rfl
  have emp : (fun _ : Empty => (∅ : Finset X)) = Empty.elim := funext fun i => i.elim
  rw [AtPair,colorPair,RealSat,comp_id,emp,e]
  exact name_colors _ _ _ _ _

def FramePalette (K : Structures L) :=
  ∀ (P : Type) [Fintype P] [Encodable P], GroundFamily (InputColors K P)

def paletteBounds [∀ n, Countable (L n)] (F : FramePalette K) (low : SingletonBounds K) :
    WiredBounds L :=
  fun P _ _ _ w => ladderLimit (F P) (input_colors low) (wiredColorPair w)

theorem palette_bounds [∀ n, Countable (L n)] (F : FramePalette K) (low : SingletonBounds K)
    {J : Structures L} (sub : ∀ X D, J X D → Nonempty X → K X D) :
    Controls J (paletteBounds F low) := by
  rintro P _ _ f w X _ D mem M h
  obtain ⟨a,d,t⟩ := h
  have m := sub _ _ mem ⟨a 0⟩
  apply ladder_limit (F P) (input_colors low) (wiredColorPair w)
    (D := Colored D (fun i => (M i : Set X))) ⟨D,_,m,rfl⟩
  obtain ⟨x,y,g⟩ := truncate_ladder (Nat.le_succ _) (show Ladder (ReadEdge D f M)
    (paletteBounds F low P f w + 1) from ⟨a,d,t⟩)
  exact ⟨x,y,fun i j => (color_pair D f M _ _).trans (g i j)⟩

def graphPalette (b : ℕ → ℕ) : FramePalette (GraphInputs (belowMinors b)) :=
  fun P _ _ => graphFrame P b

theorem graph_low (b : ℕ → ℕ) : SingletonBounds (GraphInputs (belowMinors b)) :=
  graph_singletons (fun r => ⟨b r,fun _ _ mem => mem.2 r⟩)

def graphBounds (b : ℕ → ℕ) := paletteBounds (graphPalette b) (graph_low b)

theorem graph_bounds (b : ℕ → ℕ) {J : ∀ X : Type, (X → X → Prop) → Prop}
    (blocks : ∀ X G, J X G → ∀ r, ¬ CliqueMinor G r (b r)) :
    Controls (GraphInputs J) (graphBounds b) := by
  apply palette_bounds
  rintro X _ ⟨G,mem,s,rfl⟩ ne
  exact ⟨G,⟨ne,blocks X G mem⟩,s,rfl⟩

def wireEdgeCode {f : CodeFormula L P k} (w : Wiring f) : Wiring (CodeEdge f) :=
  .ex (.conj .mark (.conj (.subst w) (.conj (.allOf fun _ => .mark)
    (.neg (.allOf fun _ => .neg (.conj .mark (.conj .eq .eq)))))))

def wireTravel {f : RealFO L P Bool} (w : Wiring f) :
    (n : ℕ) → Wiring (TravelFormula f n)
  | 0 => .neg .eq
  | n+1 => .neg (.conj (.neg (.subst w)) (.neg (.ex (.conj (.subst (wireTravel w n))
      (.conj (.neg .mark) (.subst w))))))

def wireSymTravel {f : RealFO L P Bool} (w : Wiring f) (n : ℕ) : Wiring (SymTravel f n) :=
  .neg (.conj (.neg (wireTravel w n)) (.neg (.subst (wireTravel w n))))

theorem half_obstruction (b : WiredBounds L) (ok : Controls K b) [Fintype P] [Encodable P]
    {f : RealFO L P Bool} (w : Wiring f) :
    ∃ G : Fin (2*(b P f w+1)) → Fin (2*(b P f w+1)) → Prop, Simple G ∧ ¬ GraphOutput K f G := by
  let n := b P f w+1
  have card : Fintype.card (Fin n ⊕ Fin n) = 2*n := by simp [two_mul]
  let e := Fintype.equivFinOfCardEq card
  let R := fun x y => Half n (e.symm x) (e.symm y)
  refine ⟨R,⟨?_,?_⟩,?_⟩
  · intro x
    unfold R
    cases e.symm x <;> exact id
  · intro x y
    unfold R
    cases e.symm x <;> cases e.symm y <;> exact id
  rintro ⟨Y,_,D,m,M,v,_,h⟩
  apply ok P f w Y D m M
  refine ⟨fun i => v (e (.inl i)),fun j => v (e (.inr j)),fun i j => ?_⟩
  exact (h _ _).trans (by simp [R,Half])

end SparseFO
