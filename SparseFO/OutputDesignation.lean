module
public import SparseFO.OutputPrograms

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {I A U B X N : Type} {n : ℕ}

variable [DecidableEq I] [Finite A] (F : Description L I A U B)
    (c : SymbolIndex L) [DecidableEq X] (H : FiniteTable X)
    (layout : LayoutCode A) (e : CandidateOrder I A X n)

def RealRow (x : X) := e.symm (F.book.real,fun _ => x)

theorem real_row_first (x : X) :
    FirstRow (ScanRows H layout (RenderCode F c layout) e) (RealRow F e x) = true := by
  have h := scan_rows F c H layout e
  let i := RealRow F e x
  have pos : e i = (F.book.real,fun _ => x) := e.apply_symm_apply _
  have t : SuppliedRow F c H e i (QReal F.book (SuppliedData c H) x) := by
    unfold SuppliedRow; rw [pos]; exact ⟨real_code _ _ _,rfl⟩
  refine (first_row _ _).mpr ⟨(h.live i).mpr ⟨_,t⟩,?_⟩
  intro j lt same
  obtain ⟨y,a,b⟩ := (h.same j i).mp same
  have z := h.unique _ _ _ b t
  obtain ⟨d,r⟩ := a
  have u : (e j).1 = F.book.real := congrArg Sigma.fst (r.trans z)
  have m : LiveCode F.book (SuppliedData c H) F.book.real (e j).2 := by rw [← u]; exact d
  unfold LiveCode QDom at m
  rw [ite_eq_left rfl] at m
  have f : (e j).2 = fun _ => (e j).2 F.book.first := funext fun k => m k
  have p : e j = (F.book.real,fun _ => (e j).2 F.book.first) := Prod.ext u f
  have t' : SuppliedRow F c H e j (QReal F.book (SuppliedData c H) ((e j).2 F.book.first)) := by
    unfold SuppliedRow
    generalize (e j).2 F.book.first = w at p ⊢
    rw [p]; exact ⟨real_code _ _ _,rfl⟩
  have q := real_inj F.book _ ((h.unique _ _ _ t' ⟨d,r⟩).trans z)
  exact lt.ne (e.injective (p.trans (by rw [q,pos])))

def DesignatedRow (x : X) : ResultRows F c H layout e :=
  ⟨RealRow F e x,real_row_first F c H layout e x⟩

theorem designated_row (x : X) :
    ToNode F c H layout e (DesignatedRow F c H layout e x) = QReal F.book (SuppliedData c H) x := by
  have h := scan_rows F c H layout e
  apply h.unique _ _ _ (row_value h (DesignatedRow F c H layout e x))
  change SuppliedRow _ _ _ _ (e.symm (F.book.real,fun _ => x)) _
  unfold SuppliedRow; rw [e.apply_symm_apply]; exact ⟨real_code _ _ _,rfl⟩

theorem packed_correct [Finite I] (pass : Passing F (SuppliedData c H)) :
    CorrectGraph (GraphHost (PackedFacts F c H layout e)) (LocalReader F) (SuppliedData c H)
      (Vertex.base ∘ DesignatedRow F c H layout e) := by
  let f := ToNode F c H layout e
  let a := DesignatedRow F c H layout e
  let G := PackedFacts F c H layout e
  have bij := row_bijection (scan_rows F c H layout e)
  have q : f ∘ a = QReal F.book (SuppliedData c H) := funext (designated_row _ _ _ _ _)
  refine ⟨?_,?_,?_⟩
  · intro x y u
    exact real_inj F.book _ (by rw [← q]; exact congrArg f (Vertex.base.inj u))
  · intro y
    apply (graph_domain G (.inl F.book.real) y).trans
    constructor
    · rintro ⟨b,rfl,h⟩
      obtain ⟨x,r⟩ := (real_range F.book (f b)).mp ((packed_marks F c H layout e _ _).mp h)
      exact ⟨x,congrArg Vertex.base (bij.1 ((congrFun q x).trans r))⟩
    rintro ⟨x,rfl⟩
    exact ⟨_,rfl,(packed_marks F c H layout e _ _).mpr (by
      change (f (a x)).1 = _
      rw [show f (a x) = _ from congrFun q x]; rfl)⟩
  intro n r v
  cases n with
  | zero =>
    apply (compile_correct G (.bit r) (a ∘ v)).trans
    exact (packed_bits F c H layout e r).trans (iff_of_eq
      (congrArg (SuppliedData c H 0 r) (funext fun j => j.elim0)))
  | succ n =>
    apply (compile_correct G (AddBits (L 0) (F.reader n r)) (a ∘ v)).trans
    let T : Facts (I ⊕ U) B Empty (ResultRows F c H layout e) := ⟨G.unary,G.binary,Empty.elim⟩
    apply (add_bits T G.bit _ _).trans
    apply (facts_transport (G := T) (F := QFacts F _) bij (packed_marks F c H layout e)
      (packed_edges F c H layout e) _ _).trans
    rw [← comp_assoc f a v,q]
    exact pass.correct n r v

end
end SparseFO
