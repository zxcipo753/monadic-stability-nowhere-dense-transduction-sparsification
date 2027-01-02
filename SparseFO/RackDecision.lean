module
public import SparseFO.RackTotal

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {T P V : Type} {m k w : ℕ}

/-- A fixed formula has finite binder dictionaries, even when the
formula was originally specified with abstract finite index types. -/
noncomputable def sentenceWires : {P V : Type} → (p : RealFO L P V) → Wiring p
  | _,_,.eq _ _ => .eq
  | _,_,.atom _ _ => .atom
  | _,_,.mark _ _ => .mark
  | _,_,.neg f => .neg (sentenceWires f)
  | _,_,.conj f g => .conj (sentenceWires f) (sentenceWires g)
  | _,_,@RealFO.allOf _ _ _ I _ f =>
    letI := Fintype.ofFinite I
    letI := Encodable.ofCountable I
    .allOf fun i => sentenceWires (f i)
  | _,_,@RealFO.ex _ _ _ I _ f =>
    letI := Fintype.ofFinite I
    letI := Encodable.ofCountable I
    .ex (sentenceWires f)
  | _,_,.subst _ _ f => .subst (sentenceWires f)

variable {p : Bare L Empty} (d : Wiring p) (R : GraphReader L T)

def decisionFeed (_ : Unit) : Feed (GraphQuestion (T ⊕ Empty) 0) :=
  (relayJob R d id (n := 0) Empty.elim).code

theorem decision_feed {H : Rack T m} {D : InputFamily L m}
    (ok : CorrectGraph H.graph R (inputFamily D) H.point) :
    ReadsThrough (inputFamily D) H.graph H.point p (decisionFeed d R ()).result := by
  refine ⟨ok.1,fun M => ?_⟩
  rw [decisionFeed,BinJob.ok]
  exact relay_truth R ok M d id Empty.elim Empty.elim Fin.elim0 (fun i => i.elim)

variable [Fintype T] [Encodable T]

variable [PagePlan]

noncomputable def decideOnRack (H : Rack T m) :=
  let F := decisionFeed d R
  let v := Equiv.refl (Fin H.size)
  let a := mountBank v H.graph H.point F (testNumbers T) () Empty.elim
  (a.1,mountTime v H.graph H.point F (testNumbers T) + a.2)

def DecisionTrace (H : Rack T m) :=
  let v := Equiv.refl (Fin H.size)
  let F := decisionFeed d R
  let g := mountBits v H.graph
  ShowsGraph g (H.graph.binary ()) ∧ ShelfTrace F (testNumbers T) H.size g
    (mountOrders v H.graph F) ∧
  ∀ i, SeekPosition H.point i (List.finRange m) (positionVisits H.point i (List.finRange m))
    (copyBack H.point i)

theorem rack_decision {J : ∀ X : Type, (X → X → Prop) → Prop} (nd : NowhereDense J)
    {δ : ℝ} (pos : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m (H : Rack T m) (D : InputFamily L m),
      CorrectGraph H.graph R (inputFamily D) H.point → J _ (H.graph.binary ()) →
      Simple (H.graph.binary ()) →
      DecisionTrace d R H ∧
      ((decideOnRack d R H).1 = true ↔ Interp (inputFamily D) p Empty.elim) ∧
      ((decideOnRack d R H).2:ℝ) ≤ C*((H.size:ℝ)+1)^(2+δ) := by
  obtain ⟨C,c,h⟩ := mount_bank (decisionFeed d R) (testNumbers T) (fun _ => p) nd pos
  refine ⟨C+C,by positivity,?_⟩
  intro m H D ok mem s
  obtain ⟨tr,a,t⟩ := h _ _ _ (Equiv.refl _) (inputFamily D) H.graph H.point ok.1
    (fun _ => decision_feed d R ok) mem s
  obtain ⟨b,y⟩ := t () Empty.elim
  refine ⟨⟨mount_bits _ _,tr,copy_back _⟩,b,?_⟩
  dsimp only [decideOnRack]
  rw [Nat.cast_add,add_mul]
  exact add_le_add a (y.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)) c))

end SparseFO
