module
public import SparseFO.Description

@[expose] public section
open Function
namespace SparseFO
variable {L : ℕ → Type} {I A U B X : Type} [DecidableEq I] [Finite A]
    {D : StructureOn L X} [Finite I] (F : Description L I A U B)

def QRead : {n : ℕ} → Sentence (I ⊕ U) B Empty n → QExpr F.book (Fin n)
  | _,.eq i j => QEqual i j
  | _,.unary u i => QRename (UnaryExpr F u) (Point i)
  | _,.binary b i j => QRename (PairExpr F b) (AtTwo i j)
  | _,.bit z => z.elim
  | _,.neg p => QNot (QRead p)
  | _,.conj p q => QAnd (QRead p) (QRead q)
  | _,.ex p => QSome (J := Unit) (QRename (QRead p) (Fin.cases (.inl ()) Sum.inr))

theorem q_read (D : StructureOn L X) {n : ℕ} (p : Sentence (I ⊕ U) B Empty n)
    (a : Fin n → QNode F.book D) : (QRead F p).run D a ↔ Sat (QFacts F D) p a := by
  induction p with
  | eq | unary => exact Iff.rfl
  | bit z => exact z.elim
  | binary b i j =>
    change (PairExpr F b).run D (a ∘ AtTwo i j) ↔ _
    rw [show a ∘ AtTwo i j = AtTwo (a i) (a j) by funext k; cases k <;> rfl]
    exact Iff.rfl
  | neg _ ih => exact not_congr (ih a)
  | conj _ _ ih jh => exact and_congr (ih a) (jh a)
  | @ex n p ih =>
    let f : Fin (n+1) → Unit ⊕ Fin n := Fin.cases (.inl ()) Sum.inr
    have eq (v : Unit → QNode F.book D) :
        Sum.elim v a ∘ f = Fin.cons (v ()) a := by
      funext i
      cases i using Fin.cases <;> simp [f]
    change (∃ v, (QRead F p).run D (Sum.elim v a ∘ f)) ↔ ∃ x, Sat (QFacts F D) p (Fin.cons x a)
    simp only [eq,ih]
    exact ⟨fun ⟨_,h⟩ => ⟨_,h⟩,fun ⟨x,h⟩ => ⟨Point x,h⟩⟩

def RealTest {n : ℕ} (p : Sentence (I ⊕ U) B Empty n) : Bare L (Fin n) :=
  .subst id Prod.fst ((QRead F p).code (fun _ => F.book.real))

theorem real_test (D : StructureOn L X) {n : ℕ} (p : Sentence (I ⊕ U) B Empty n)
    (v : Fin n → X) :
    Interp D (RealTest F p) v ↔ Sat (QFacts F D) p (QReal F.book D ∘ v) :=
  ((QRead F p).sound D (fun _ => F.book.real) (v ∘ Prod.fst) (QReal F.book D ∘ v)
    (fun j => ⟨real_code F.book D (v j),rfl⟩)).trans (q_read F D p _)

abbrev PositiveSymbols (L : ℕ → Type) := Σ n, L (n+1)

def ReaderCheck [Finite (PositiveSymbols L)] : Bare L Empty :=
  .allOf fun u : PositiveSymbols L =>
    QEvery (QIff (RealTest F (F.reader u.1 u.2)) (.atom u.2 id))

def ReadsInput (D : StructureOn L X) :=
  ∀ n r v, Sat (QFacts F D) (F.reader n r) (QReal F.book D ∘ v) ↔ D (n+1) r v

theorem reader_check [Finite (PositiveSymbols L)] (D : StructureOn L X) :
    Interp D (ReaderCheck F) Empty.elim ↔ ReadsInput F D := by
  change (∀ u : PositiveSymbols L, Interp D
    (QEvery (QIff (RealTest F (F.reader u.1 u.2)) (.atom u.2 id))) Empty.elim) ↔ _
  simp only [q_every,q_iff,real_test]
  exact ⟨fun h n r => h ⟨n,r⟩,fun h u => h _ u.2⟩

variable [Finite U] [Finite B] [Finite (PositiveSymbols L)]

def LocalOK : Bare L Empty :=
  .conj (SortCheck F) (.conj (StoredCheck F) (ReaderCheck F))

structure Passing (D : StructureOn L X) : Prop where
  kernels : ValidKernels F.book D
  entries : ∀ i, Interp D (EntryCheck (F.step i)) Empty.elim
  unary : ∀ u, InvariantTable F.book D (F.colors u)
  binary : ∀ b, InvariantTable F.book D (F.pairs b)
  ban : ∀ b, ¬ RectangleOf ((QFacts F D).binary b) (F.bound b)
  correct : ReadsInput F D

theorem local_ok (D : StructureOn L X) : Interp D (LocalOK F) Empty.elim ↔ Passing F D := by
  have eq : Interp D (LocalOK F) Empty.elim ↔ Interp D (KernelCheck F.book) Empty.elim ∧
      (∀ i, Interp D (EntryCheck (F.step i)) Empty.elim) ∧ Interp D (StoredCheck F) Empty.elim ∧
      Interp D (ReaderCheck F) Empty.elim :=
    ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩
  rw [eq,kernel_check,stored_check,reader_check]
  exact ⟨fun ⟨a,b,⟨c,d⟩,e⟩ => ⟨a,b,c,fun j => (d j).1,fun j => (d j).2,e⟩,
    fun h => ⟨h.kernels,h.entries,⟨h.unary,fun j => ⟨h.binary j,h.ban j⟩⟩,h.correct⟩⟩

end SparseFO
