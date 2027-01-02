module
public import SparseFO.CodeLimits

@[expose] public section
open Filter Function Finset
open scoped Classical
namespace SparseFO

/-- Rules for one flattened tagged point. Images use the list rule
with one position. Predicates for intermediate relations may be kept
in the full language, and need not be in the final signature. -/
inductive SortRule (T : ℕ → Type) : Type 1 where
  | real
  | pair (left right : SortRule T) (s : ℕ) (dom : Bare T TwoRoles)
      (graph : Bare T (TwoRoles ⊕ Unit))
  | many (prev : SortRule T) (k t : ℕ) (graph : Bare T (Fin k ⊕ Unit))

variable {L T : ℕ → Type} {W X A J : Type} {D : StructureOn L W}
    {E : StructureOn T X} {q : (A → W) → X} {M : Set X}

def RuleGraph (E : StructureOn T X) (p : Bare T (J ⊕ Unit)) (v : J → X) (x : X) :=
  Interp E p (Sum.elim v (Point x))

def ByRule (E : StructureOn T X) (q : (A → W) → X) : SortRule T → X → Prop
  | .real,x => ∃ w, q (fun _ => w) = x
  | .pair a b s d g,x =>
      (¬ RectangleOf (AtPair E d) s) ∧ ∃ y z, ByRule E q a y ∧ ByRule E q b z ∧
        AtPair E d y z ∧ ∀ w, RuleGraph E g (AtTwo y z) w ↔ x = w
  | .many a k t g,x =>
      0 < t ∧ 2*t ≤ k+1 ∧ Recovered t (RuleGraph E g) ∧
      ∃ v, (∀ i, ByRule E q a (v i)) ∧ RuleGraph E g v x

variable {B : Set W} {C : Chart D B X}

def ReadsFull (E : StructureOn T X) (C : Chart D B X) :=
  ∀ {I : Type} [Finite I] {R : (I → X) → Prop}, Over E (Resident C) R →
    ReadsOne (TupleChart (fun _ : I => C)) R

theorem rules_allowed (h : ReadsFull E C) (x : X) (a : SortRule T)
    (e : ByRule E C.read a x) : AllowedPoint D B C x := by
  induction a generalizing x with
  | real =>
    obtain ⟨w,rfl⟩ := e
    refine .image (R := fun y z => C.read (fun _ => y) = z) (.real w) ?_ (fun _ => Iff.rfl)
    exact over_slice C.kernel (fun _ => Sum.inl ()) Sum.inr
  | pair a b s d g ia ib =>
    obtain ⟨ban,y,z,ey,ez,rel,one⟩ := e
    have test : ReadsTwo C C (AtPair E d) := by
      have t := h (bare_over E d (Resident C))
      apply over_congr (over_pre t (fun i => Sum.elim (fun _ => Sum.inl i.2)
        (fun _ => Sum.inr i.2) i.1))
      intro v
      apply iff_of_eq
      unfold AtPair Interp
      rw [show (Empty.elim : Empty → Finset X) = fun _ => ∅ from funext fun i => i.elim]
      apply congrArg (RealSat E d (fun _ => ∅))
      funext i; cases i <;> rfl
    refine .image (R := fun u : X × X => RuleGraph E g (AtTwo u.1 u.2))
      (.pair (ia y ey) (ib z ez) test rel ban) ?_ one
    have t := h (bare_over E g (Resident C))
    let f : (Σ _ : TwoRoles ⊕ Unit, C.slot) → (C.slot ⊕ C.slot) ⊕ C.slot :=
      fun i => Sum.elim (Sum.elim (fun _ => .inl (.inl i.2)) (fun _ => .inl (.inr i.2)))
        (fun _ => .inr i.2) i.1
    apply over_congr (over_pre t f)
    intro v
    apply iff_of_eq
    apply congrArg (Interp E g)
    funext i
    rcases i with (i|i)
    · cases i <;> rfl
    rfl
  | many a k t g ih =>
    obtain ⟨pos,sz,recov,v,hv,hit⟩ := e
    refine .list (fun i => ih _ (hv i)) ?_ hit recov pos sz
    have test := h (bare_over E g (Resident C))
    let f : (Σ _ : Fin k ⊕ Unit, C.slot) → (Σ _ : Fin k, C.slot) ⊕ C.slot :=
      fun i => Sum.elim (fun j => .inl ⟨j,i.2⟩) (fun _ => .inr i.2) i.1
    apply over_congr (over_pre test f)
    intro v
    apply iff_of_eq
    apply congrArg (Interp E g)
    funext i; cases i <;> rfl

end SparseFO
