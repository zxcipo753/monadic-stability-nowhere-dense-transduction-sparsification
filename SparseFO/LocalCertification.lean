module
public import SparseFO.DescriptionDisplay
public import Mathlib.Data.Fintype.Pi

@[expose] public section
open Function
namespace SparseFO

structure GraphReader (L : ℕ → Type) (T : Type) where
  domain : Sentence T Unit Empty 1
  read : ∀ n, L n → Sentence T Unit Empty n

variable {L : ℕ → Type} {I A U B N T X Y : Type} {n : ℕ}

def CorrectGraph (G : Facts T Unit Empty Y) (R : GraphReader L T) (D : StructureOn L X)
    (f : X → Y) :=
  Injective f ∧ (∀ y, Sat G R.domain (fun _ => y) ↔ ∃ x, f x = y) ∧
  ∀ n r v, Sat G (R.read n r) (f ∘ v) ↔ D n r v

def AddBits (N : Type) : {n : ℕ} → Sentence U B Empty n → Sentence U B N n
  | _,.eq i j => .eq i j
  | _,.unary u i => .unary u i
  | _,.binary b i j => .binary b i j
  | _,.bit e => e.elim
  | _,.conj p q => .conj (AddBits N p) (AddBits N q)
  | _,.neg p => .neg (AddBits N p)
  | _,.ex p => .ex (AddBits N p)

theorem add_bits (G : Facts U B Empty Y) (z : N → Prop) (p : Sentence U B Empty n)
    (v : Fin n → Y) :
    Sat ⟨G.unary,G.binary,z⟩ (AddBits N p) v ↔ Sat G p v := by
  induction p with
  | eq | unary | binary => exact Iff.rfl
  | bit e => exact e.elim
  | conj p q ih jh => exact and_congr (ih v) (jh v)
  | neg p ih => exact not_congr (ih v)
  | ex p ih => exact exists_congr fun x => ih (Fin.cons x v)

variable [DecidableEq I] [Finite A] (F : Description L I A U B) {D : StructureOn L X}

abbrev LocalPalette (_F : Description L I A U B) := Tag (I ⊕ U) B (L 0)

def LocalReader : GraphReader L (LocalPalette F) where
  domain := .unary (.data (.inl F.book.real)) 0
  read
    | 0,r => Compile (.bit r)
    | n+1,r => Compile (AddBits (L 0) (F.reader n r))

def LocalFacts (D : StructureOn L X) : Facts (I ⊕ U) B (L 0) (QNode F.book D) :=
  ⟨(QFacts F D).unary,(QFacts F D).binary,fun r => D 0 r Fin.elim0⟩

abbrev BuiltHost (D : StructureOn L X) := GraphHost (LocalFacts F D)

def LocalPoint (D : StructureOn L X) : X → Vertex B (QNode F.book D) :=
  Vertex.base ∘ QReal F.book D

theorem local_domain (D : StructureOn L X) (y : Vertex B (QNode F.book D)) :
    Sat (BuiltHost F D) (LocalReader F).domain (fun _ => y) ↔ ∃ x, LocalPoint F D x = y := by
  apply (graph_domain (LocalFacts F D) (.inl F.book.real) y).trans
  constructor
  · rintro ⟨u,rfl,e⟩
    obtain ⟨x,rfl⟩ := (real_range F.book u).mp e
    exact ⟨x,rfl⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,rfl,rfl⟩

theorem local_decode [Finite I] (pass : Passing F D) :
    CorrectGraph (BuiltHost F D) (LocalReader F) D (LocalPoint F D) := by
  refine ⟨fun _ _ e => real_inj F.book D (Vertex.base.inj e),local_domain F D,?_⟩
  intro n r v
  cases n with
  | zero =>
    apply (compile_correct (LocalFacts F D) (.bit r) (QReal F.book D ∘ v)).trans
    exact iff_of_eq (congrArg (D 0 r) (funext fun j => j.elim0))
  | succ n =>
    apply (compile_correct (LocalFacts F D) (AddBits (L 0) (F.reader n r))
      (QReal F.book D ∘ v)).trans
    exact (add_bits (QFacts F D) _ (F.reader n r) _).trans (pass.correct n r v)

variable [Finite I] [Finite B]

theorem finite_host [Finite X] (D : StructureOn L X) :
    Finite (Vertex B (QNode F.book D)) := by
  classical
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite X
  have small (i) : Finite (QFiber F.book D i) := by
    let g : {a // LiveCode F.book D i a} → QFiber F.book D i :=
      fun a => (QMk F.book D i a.val a.property).2
    apply Finite.of_surjective g
    rintro ⟨_,a,h,rfl⟩
    exact ⟨⟨a,h⟩,rfl⟩
  let _ : ∀ i, Fintype (QFiber F.book D i) := fun i => Fintype.ofFinite _
  infer_instance

variable [Finite U] [Finite (PositiveSymbols L)]

theorem passing_sparse (h : LadderBook L) (r : ℕ) :
    ∃ n, 2 ≤ n ∧ ∀ (X : Type) (D : StructureOn L X), Gamma h X D →
      Interp D (LocalOK F) Empty.elim → ¬ CliqueMinor ((BuiltHost F D).binary ()) r n := by
  obtain ⟨b,g⟩ := passing_exclusion F h (PortLabels B) r
  exact ⟨b+2,by omega,fun X D m ok bad => g X D m ok (graph_minor (LocalFacts F D) bad)⟩

/-- The certificate and graph reader are fixed before the structure,
the singleton bounds and the requested depth. -/
theorem local_certification :
    (∀ (X : Type) (D : StructureOn L X), Interp D (LocalOK F) Empty.elim ↔ Passing F D) ∧
    (∀ (X : Type) [Finite X] (D : StructureOn L X), Interp D (LocalOK F) Empty.elim →
      Finite (Vertex B (QNode F.book D)) ∧ Simple ((BuiltHost F D).binary ()) ∧
      CorrectGraph (BuiltHost F D) (LocalReader F) D (LocalPoint F D)) ∧
    ∀ (h : LadderBook L) (r : ℕ), ∃ n, 2 ≤ n ∧ ∀ (X : Type) (D : StructureOn L X),
      Gamma h X D → Interp D (LocalOK F) Empty.elim →
        ¬ CliqueMinor ((BuiltHost F D).binary ()) r n :=
  ⟨fun _ => local_ok F,fun _ _ D pass => ⟨finite_host F D,graph_simple (LocalFacts F D),
    local_decode F ((local_ok F D).mp pass)⟩,passing_sparse F⟩

end SparseFO
