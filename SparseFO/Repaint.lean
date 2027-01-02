module
public import SparseFO.OrderedSyntax

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {P Q V X J I : Type}

def Repaint : {P V : Type} → RealFO L P V →
    (P → RealFO L Q (Unit ⊕ J)) → RealFO L Q (V ⊕ J)
  | _,_,.eq i j,_ => .eq (.inl i) (.inl j)
  | _,_,.atom r u,_ => .atom r (Sum.inl ∘ u)
  | _,_,.mark p i,f => .subst id (Sum.map (fun _ => i) id) (f p)
  | _,_,.neg p,f => .neg (Repaint p f)
  | _,_,.conj p q,f => .conj (Repaint p f) (Repaint q f)
  | _,_,@RealFO.allOf _ _ _ K _ p,f => .allOf (fun i : K => Repaint (p i) f)
  | _,_,@RealFO.ex _ _ _ K _ p,f => .ex (I := K)
    (.subst id (Equiv.sumAssoc _ _ _) (Repaint p f))
  | _,_,.subst u v p,f => .subst id (Sum.map v id) (Repaint p (f ∘ u))

theorem repaint_truth (D : StructureOn L X) (p : RealFO L P V)
    (M : P → Finset X) (N : Q → Finset X) (f : P → RealFO L Q (Unit ⊕ J))
    (v : V → X) (w : J → X)
    (h : ∀ i x, RealSat D (f i) N (Sum.elim (Point x) w) ↔ x ∈ M i) :
    RealSat D (Repaint p f) N (Sum.elim v w) ↔ RealSat D p M v := by
  induction p with
  | eq | atom => exact Iff.rfl
  | mark i j =>
    rw [Repaint,RealSat,RealSat,comp_id,show Sum.elim v w ∘ Sum.map (fun _ : Unit => j) id =
      Sum.elim (Point (v j)) w by funext k; cases k <;> rfl]
    exact h _ _
  | neg _ ih => exact not_congr (ih _ _ v h)
  | conj _ _ ih jh => exact and_congr (ih _ _ v h) (jh _ _ v h)
  | allOf _ ih => exact forall_congr' fun i => ih i _ _ v h
  | @ex P V I _ p ih =>
    rw [Repaint,RealSat,RealSat]
    refine exists_congr fun a => ?_
    rw [RealSat,comp_id,show Sum.elim a (Sum.elim v w) ∘ (Equiv.sumAssoc I V J) =
        Sum.elim (Sum.elim a v) w by funext k; rcases k with (i|i)|i <;> rfl]
    exact ih _ _ _ h
  | subst g t _ ih =>
    rw [Repaint,RealSat,comp_id,show Sum.elim v w ∘ Sum.map t id =
      Sum.elim (v ∘ t) w by funext k; cases k <;> rfl]
    exact ih _ _ _ (fun i => h (g i))

def FreshPaint (p : RealFO L P Empty) (f : P → RealFO L Q (Unit ⊕ J)) : RealFO L Q J :=
  .subst id (Sum.elim Empty.elim id) (Repaint p f)

theorem fresh_paint (D : StructureOn L X) (p : RealFO L P Empty)
    (M : P → Finset X) (N : Q → Finset X) (f : P → RealFO L Q (Unit ⊕ J))
    (w : J → X) (h : ∀ i x, RealSat D (f i) N (Sum.elim (Point x) w) ↔ x ∈ M i) :
    RealSat D (FreshPaint p f) N w ↔ RealSat D p M Empty.elim := by
  rw [FreshPaint,RealSat,comp_id,show w ∘ Sum.elim (Empty.elim : Empty → J) id =
      Sum.elim Empty.elim w by funext k; rcases k with k|k; exact k.elim; rfl]
  exact repaint_truth _ _ _ _ _ _ _ h

def IfTest (p q r : RealFO L P V) : RealFO L P V :=
  .conj (.neg (.conj p (.neg q))) (.neg (.conj (.neg p) (.neg r)))

theorem if_test (D : StructureOn L X) (p q r : RealFO L P V) (M : P → Finset X) (v : V → X) :
    RealSat D (IfTest p q r) M v ↔ if RealSat D p M v then RealSat D q M v else RealSat D r M v := by
  simp only [IfTest,RealSat]; split <;> tauto

def BitTest [Nonempty V] (b : Prop) : RealFO L P V :=
  if b then .eq Classical.ofNonempty Classical.ofNonempty else .neg (.eq Classical.ofNonempty Classical.ofNonempty)

theorem bit_test [Nonempty V] (D : StructureOn L X) (b : Prop) (M : P → Finset X) (v : V → X) :
    RealSat D (BitTest b) M v ↔ b := by by_cases g : b <;> simp [g,BitTest,RealSat]

end
end SparseFO
