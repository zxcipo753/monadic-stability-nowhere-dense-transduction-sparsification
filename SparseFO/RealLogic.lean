module
public import SparseFO.Slices
public import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace SparseFO

abbrev StructureOn (L : ℕ → Type) (X : Type) := ∀ k, L k → (Fin k → X) → Prop

abbrev Structures (L : ℕ → Type) := ∀ X : Type, StructureOn L X → Prop

/-- A relational language with equality, unary marks, finite conjunctions,
simultaneous substitution of variables and mark names, and finite blocks
of existential quantifiers. A block may also have size zero. -/
inductive RealFO (L : ℕ → Type) : Type → Type → Type 1 where
  | eq {P V} : V → V → RealFO L P V
  | atom {P V k} : L k → (Fin k → V) → RealFO L P V
  | mark {P V} : P → V → RealFO L P V
  | neg {P V} : RealFO L P V → RealFO L P V
  | conj {P V} : RealFO L P V → RealFO L P V → RealFO L P V
  | allOf {P V I : Type} [Finite I] : (I → RealFO L P V) → RealFO L P V
  | ex {P V I : Type} [Finite I] : RealFO L P (I ⊕ V) → RealFO L P V
  | subst {P V Q W} : (P → Q) → (V → W) → RealFO L P V → RealFO L Q W

variable {L : ℕ → Type} {P V Q W I X : Type} {m n : ℕ}
open scoped Classical

def RealSat (D : StructureOn L X) : {P V : Type} → RealFO L P V →
    (P → Finset X) → (V → X) → Prop
  | _,_,.eq i j,_,a => a i = a j
  | _,_,.atom s v,_,a => D _ s (a ∘ v)
  | _,_,.mark p v,M,a => a v ∈ M p
  | _,_,.neg f,M,a => ¬ RealSat D f M a
  | _,_,.conj f g,M,a => RealSat D f M a ∧ RealSat D g M a
  | _,_,@RealFO.allOf _ _ _ _ _ f,M,a => ∀ i, RealSat D (f i) M a
  | _,_,@RealFO.ex _ _ _ _ _ f,M,a => ∃ x, RealSat D f M (Sum.elim x a)
  | _,_,.subst g h f,M,a => RealSat D f (M ∘ g) (a ∘ h)

abbrev BlockFO (L : ℕ → Type) (P : Type) (m n : ℕ) := RealFO L P (Fin m ⊕ Fin n)

def Evaluate (D : StructureOn L X) (f : BlockFO L P m n) (M : P → Finset X)
    (a : Fin m → X) (b : Fin n → X) := RealSat D f M (Sum.elim a b)

def UniformBound (K : Structures L) (f : BlockFO L P m n) :=
  ∃ N, ∀ (X : Type) (D : StructureOn L X), K X D → ∀ M, ¬ Ladder (Evaluate D f M) N

def SingletonBounds (K : Structures L) :=
  ∀ P : Type, [Finite P] → ∀ f : BlockFO L P 1 1, UniformBound K f

def Controlled (K : Structures L) (m n : ℕ) :=
  ∀ P : Type, [Finite P] → ∀ f : BlockFO L P m n, UniformBound K f

def NameInputs [Finite I] (f : RealFO L P V) (σ : V → I ⊕ W) : RealFO L (I ⊕ P) W :=
  .ex (.conj (.allOf fun i : I => .mark (.inl i) (.inl i)) (.subst Sum.inr σ f))

def Names (a : I → X) (M : P → Finset X) : I ⊕ P → Finset X :=
  Sum.elim (fun i => {a i}) M

theorem names_correct [Finite I] (D : StructureOn L X) (f : RealFO L P V)
    (σ : V → I ⊕ W) (t : I → X) (M : P → Finset X) (a : W → X) :
    RealSat D (NameInputs f σ) (Names t M) a ↔ RealSat D f M (Sum.elim t a ∘ σ) := by
  simp only [NameInputs,RealSat,Names,Sum.elim_inl,Finset.mem_singleton]
  constructor
  · rintro ⟨u,h,hu⟩
    have eq : u = t := funext h
    subst u
    exact hu
  exact fun h => ⟨t,fun _ => rfl,h⟩

noncomputable def Toggle (e : Prop) (f : RealFO L P V) := if e then RealFO.neg f else f

theorem toggle_correct (D : StructureOn L X) (f : RealFO L P V) (M : P → Finset X)
    (a : V → X) (e : Prop) :
    RealSat D (Toggle e f) M a ↔ RealSat D f M a ≠ e := by
  by_cases he : e <;> simp [Toggle,he,RealSat]

def SplitLast (m n : ℕ) : Fin m ⊕ Fin (n+1) → Unit ⊕ (Fin m ⊕ Fin n) :=
  Sum.elim (fun i => .inr (.inl i)) (Fin.cases (.inl ()) fun j => .inr (.inr j))

def ThreeBlocks (D : StructureOn L X) (f : BlockFO L P m (n+1)) (M : P → Finset X)
    (a : Fin m → X) (b : Fin n → X) (z : X) := Evaluate D f M a (Fin.cons z b)

noncomputable def Shorten (f : BlockFO L P m (n+1)) (e : Prop) : BlockFO L (Unit ⊕ P) m n :=
  Toggle e (.ex (.conj (.mark (.inl ()) (.inl ()))
    (Toggle e (.subst Sum.inr (SplitLast m n) f))))

theorem shortened (D : StructureOn L X) (f : BlockFO L P m (n+1)) (M : P → Finset X)
    (S : Finset X) (e : Prop) :
    Evaluate D (Shorten f e) (Sum.elim (fun _ => S) M) = MarkedSlice (ThreeBlocks D f M) S e := by
  funext a b
  unfold Evaluate Shorten MarkedSlice
  rw [toggle_correct]
  congr 1
  apply propext
  simp only [RealSat,toggle_correct,Sum.elim_inl]
  have key (u : Unit → X) :
      Sum.elim u (Sum.elim a b) ∘ SplitLast m n = Sum.elim a (Fin.cons (u ()) b) := by
    funext i
    rcases i with i|j
    · rfl
    cases j using Fin.cases <;> rfl
  constructor
  · rintro ⟨u,hu,ne⟩
    rw [key] at ne
    exact ⟨u (),hu,ne⟩
  rintro ⟨x,hx,ne⟩
  exact ⟨fun _ => x,hx,by rw [key]; exact ne⟩

theorem bound_lift {K : Structures L} {f : BlockFO L P m n}
    {N B : ℕ} (h : ∀ X D, K X D → ∀ M, ¬ Ladder (Evaluate D f M) N)
    (le : N ≤ B) {D : StructureOn L X} (hD : K X D) (M : P → Finset X) :
    ¬ Ladder (Evaluate D f M) B := fun bad => h X D hD M (ladder_smaller le bad)

theorem flip_control {K : Structures L} (h : Controlled K n m) : Controlled K m n := by
  intro P _ f
  obtain ⟨N,low⟩ := h P (.subst id Sum.swap f)
  refine ⟨N,fun X D hD M bad => low X D hD M ?_⟩
  have eq : Evaluate D (.subst id Sum.swap f) M = flip (Evaluate D f M) := by
    funext a b
    have key : Sum.elim a b ∘ Sum.swap = Sum.elim b a := by funext i; cases i <;> rfl
    simp only [Evaluate,RealSat,flip,key,Function.comp_id]
  rw [eq]
  exact ladder_flip bad

end SparseFO
