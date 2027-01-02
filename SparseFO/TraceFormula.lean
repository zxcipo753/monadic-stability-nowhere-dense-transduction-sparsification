module
public import SparseFO.MistakeCodes
public import SparseFO.QuotientBook

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {X V : Type} {D : StructureOn L X} {d : ℕ}

def SignedTest (p : Bare L V) : Option Bool → Bare L V
  | none => .allOf (I := Empty) Empty.elim
  | some true => p
  | some false => .neg p

theorem signed_test (p : Bare L V) (b : Option Bool) (v : V → X) :
    Interp D (SignedTest p b) v ↔ AcceptSign b (Interp D p v) := by
  rcases b with _|(_|_)
  · exact iff_of_true (fun j => j.elim) trivial
  · exact Iff.rfl
  exact Iff.rfl

def SplitVar (r : Bare L TwoRoles) (p : Bare L (Unit ⊕ V)) (b : Bool) :
    Bare L (Unit ⊕ (Unit ⊕ V)) :=
  .conj (.subst id (Sum.map id Sum.inr) p)
    (SignedTest (EdgeInstance r (.inl ()) (.inr (.inl ()))) (some b))

def RowEval (D : StructureOn L X) (p : Bare L (Unit ⊕ V)) (v : V → X) (u : X) :=
  Interp D p (Sum.elim (Point u) v)

theorem split_var (D : StructureOn L X) (r : Bare L TwoRoles) (p : Bare L (Unit ⊕ V))
    (b : Bool) (v : V → X) (x : Unit → X) :
    RowEval D (SplitVar r p b) (Sum.elim x v) =
      fun u => RowEval D p v u ∧ AcceptSign (some b) (AtPair D r u (x ())) := by
  funext u
  apply propext
  let a := Sum.elim (Point u) (Sum.elim x v)
  have e : a ∘ Sum.map id Sum.inr = Sum.elim (Point u) v := by funext i; cases i <;> rfl
  apply and_congr
  · exact iff_of_eq (congrArg (Interp D p) e)
  apply (signed_test _ _ _).trans
  rw [edge_instance]
  exact Iff.rfl

def RankFormula (r : Bare L TwoRoles) : (d : ℕ) → {V : Type} → Bare L (Unit ⊕ V) → Bare L V
  | 0,_,p => .ex p
  | k+1,_,p => .ex (I := Unit) (.conj (RankFormula r k (SplitVar r p true))
      (RankFormula r k (SplitVar r p false)))

theorem rank_formula (D : StructureOn L X) (r : Bare L TwoRoles) (d : ℕ)
    (p : Bare L (Unit ⊕ V)) (v : V → X) :
    Interp D (RankFormula r d p) v ↔ Tree (AtPair D r) d (RowEval D p v) := by
  induction d generalizing V with
  | zero =>
    constructor
    · rintro ⟨u,h⟩
      have e : u = Point (u ()) := by funext i; cases i; rfl
      exact ⟨u (),by rw [e] at h; exact h⟩
    exact fun ⟨x,h⟩ => ⟨Point x,h⟩
  | succ k ih =>
    have e (x : Unit → X) (b) := (ih (SplitVar r p b) (Sum.elim x v)).trans
      (iff_of_eq (congrArg (Tree _ k) (split_var _ _ _ _ _ _)))
    constructor
    · rintro ⟨x,a,g⟩
      exact ⟨x (),(e x true).mp a,(e x false).mp g⟩
    rintro ⟨x,a,g⟩
    exact ⟨Point x,(e _ true).mpr a,(e _ false).mpr g⟩

abbrev TraceSlots (d : ℕ) := Unit ⊕ (Unit ⊕ Fin d)

def GuessFormula (r : Bare L TwoRoles) (p : SignedSample d) : Bare L (TraceSlots d) :=
  RankFormula r p.1.val (.conj
    (.allOf fun i => SignedTest (EdgeInstance r (.inl ()) (.inr (.inr (.inr i)))) (p.2 i))
    (EdgeInstance r (.inl ()) (.inr (.inl ()))))

def WithQuery (x y : X) (v : Fin d → X) : TraceSlots d → X :=
  Sum.elim (Point x) (Sum.elim (Point y) v)

theorem guess_formula (D : StructureOn L X) (r : Bare L TwoRoles) (p : SignedSample d)
    (x y : X) (v : Fin d → X) :
    Interp D (GuessFormula r p) (WithQuery x y v) ↔
    GuessTrace (AtPair D r) (fun _ => True) p v x := by
  rw [GuessFormula,rank_formula]
  apply iff_of_eq
  apply congrArg (Tree _ _)
  funext u
  apply propext
  refine and_congr ?_ (edge_instance _ _ _ _ _)
  apply Iff.trans _ (and_iff_right trivial).symm
  apply forall_congr'
  intro i
  apply (signed_test _ _ _).trans
  rw [edge_instance]
  exact Iff.rfl

def TraceFormula (r : Bare L TwoRoles) (p : SignedSample d) : CodeFormula L Unit d :=
  let t := QIff (GuessFormula r p) (EdgeInstance r (.inr (.inl ())) (.inl ()))
  .conj (.allOf fun i => .mark () (.inr i))
    (.neg (.ex (I := Unit) (.conj (.mark () (.inl ())) (.neg (.subst Empty.elim id t)))))

theorem trace_formula (D : StructureOn L X) (r : Bare L TwoRoles) (p : SignedSample d)
    (A : Finset X) (y : X) (v : Fin d → X) :
    IsCode D (TraceFormula r p) (fun _ => A) y v ↔ (∀ i, v i ∈ A) ∧
      ∀ x ∈ A, GuessTrace (AtPair D r) (fun _ => True) p v x ↔ AtPair D r y x := by
  let t := QIff (GuessFormula r p) (EdgeInstance r (.inr (.inl ())) (.inl ()))
  have g (a : Unit → X) : RealSat D (.subst Empty.elim id t) (fun _ : Unit => A)
      (Sum.elim a (Sum.elim (Point y) v)) ↔
      (GuessTrace (AtPair D r) (fun _ => True) p v (a ()) ↔ AtPair D r y (a ())) := by
    have z : (fun _ : Unit => A) ∘ (Empty.elim : Empty → Unit) = Empty.elim :=
      funext fun i => i.elim
    rw [RealSat,z,comp_id]
    change Interp D t _ ↔ _
    rw [show a = Point (a ()) by funext i; cases i; rfl]
    change Interp D t (WithQuery (a ()) y v) ↔ _
    unfold t
    rw [q_iff,guess_formula,edge_instance]
    exact Iff.rfl
  apply and_congr Iff.rfl
  exact ⟨fun h x hx => (g (Point x)).mp (not_not.mp fun b => h ⟨Point x,hx,b⟩),
    fun h ⟨a,ha,b⟩ => b ((g a).mpr (h _ ha))⟩

end SparseFO
