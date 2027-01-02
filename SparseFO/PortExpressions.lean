module
public import SparseFO.LocalCertification

@[expose] public section
open Function
namespace SparseFO
variable {L : ℕ → Type} {I A U B X V : Type} [DecidableEq I] [Finite A]
    {P : SortBook L I A} {D : StructureOn L X}

def QTruth (b : Prop) [Decidable b] : QExpr P V where
  code _ := QConst b
  run _ _ := b
  sound D _ w _ _ := q_const b D w

def PortVertex : PortLabels B → X → Vertex B X
  | none,_ => .marker
  | some none,x => .base x
  | some (some (false,b)),x => .left b x
  | some (some (true,b)),x => .right b x

theorem port_vertex (d : X) (v : Vertex B X) : PortVertex (PortOf v) (ForgetPort d v) = v := by
  cases v <;> rfl

variable [DecidableEq B]

def PortAgree (s t : PortLabels B) (i j : V) : QExpr P V :=
  if s = t then if s = none then QTruth True else QEqual i j else QTruth False

theorem port_agree (s t : PortLabels B) (i j : V) (v : V → QNode P D) :
    (PortAgree s t i j).run D v ↔ PortVertex s (v i) = PortVertex t (v j) := by
  by_cases eq : s = t
  · subst t
    rw [PortAgree,ite_eq_left rfl]
    rcases s with _|(_|⟨_|_,b⟩) <;> simp [QTruth,QEqual,PortVertex]
  rw [PortAgree,ite_eq_right eq]
  have e (a : PortLabels B) (x : QNode P D) : PortOf (PortVertex a x) = a := by
    rcases a with _|(_|⟨_|_,b⟩) <;> rfl
  exact iff_of_false id fun h => eq ((e s _).symm.trans ((congrArg PortOf h).trans (e t _)))

variable (F : Description L I A U B)

def PortContact (i j : V) : PortLabels B → PortLabels B → QExpr F.book V
  | some none,some (some _) => QEqual i j
  | some (some _),some none => QEqual j i
  | some (some (false,b)),some (some (true,c)) =>
      QAnd (QTruth (b = c)) (QRename (PairExpr F b) (AtTwo i j))
  | some (some (true,c)),some (some (false,b)) =>
      QAnd (QTruth (b = c)) (QRename (PairExpr F b) (AtTwo j i))
  | _,_ => QTruth False

theorem port_contact (s t : PortLabels B) (i j : V) (v : V → QNode F.book D) :
    (PortContact F i j s t).run D v ↔
      Edge (LocalFacts F D) (PortVertex s (v i)) (PortVertex t (v j)) := by
  have e (a b : V) : v ∘ AtTwo a b = AtTwo (v a) (v b) := by funext k; cases k <;> rfl
  rcases s with _|(_|⟨_|_,b⟩) <;> rcases t with _|(_|⟨_|_,c⟩) <;> try exact Iff.rfl
  all_goals
    apply and_congr Iff.rfl
    unfold QRename
    simp only [e]
    exact Iff.rfl

def PortAssignment (t : V → PortLabels B) (v : V → QNode F.book D) :=
  fun i => PortVertex (t i) (v i)

def PortWalk (t : V → PortLabels B) (i : V) : (r : ℕ) → (Fin (r+1) → V) → QExpr F.book V
  | 0,f => PortAgree (t (f 0)) (t i) (f 0) i
  | r+1,f => QAnd (QEither (PortAgree (t (f 0)) (t (f 1)) (f 0) (f 1))
      (PortContact F (f 1) (f 0) (t (f 1)) (t (f 0)))) (PortWalk t i r (f ∘ Fin.succ))

theorem port_walk {r : ℕ} (t : V → PortLabels B) (i : V) (f : Fin (r+1) → V)
    (v : V → QNode F.book D) :
    (PortWalk F t i r f).run D v ↔ ToCenter (Edge (LocalFacts F D))
      (PortAssignment F t v i) r (PortAssignment F t v ∘ f) := by
  induction r with
  | zero => exact port_agree _ _ _ _ _
  | succ r ih =>
    rw [PortWalk,ToCenter]
    exact and_congr (or_congr (port_agree _ _ _ _ _) (port_contact F _ _ _ _ _)) (ih _)

end SparseFO
