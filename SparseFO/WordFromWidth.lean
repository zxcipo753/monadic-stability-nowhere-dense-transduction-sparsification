module
public import SparseFO.TapeReadout

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {W X B : Type} {d : ℕ} {F : B → X → X → Prop} {π : X → X} {a b : X}
  {A : Tape X B W} {P : PortPlan F π (Fuse a b π) d}

theorem split_width (h : TapeOK A F (Fuse a b π)) (g : PendingBound F (Fuse a b π) d)
    (u : CanFinish A.before (TapeSupport A F (Fuse a b π)) (StampWidth d)) :
    CanFinish (SplitTape A P).before (TapeSupport (SplitTape A P) F π) (StampWidth d) := by
  refine support_step (p := Origin) u (tape_degree h g) Detail ?_
    (fun _ _ e => stamp_lift e) (fun _ _ e => split_support e) le_rfl
  intro x y e q
  obtain ⟨u,v⟩ := Prod.mk.inj q
  exact Prod.ext (Prod.ext e u) v

def FirstTape (X B : Type) : Tape X B Unit :=
  ⟨fun _ _ => False,fun _ _ => False,fun _ => False,fun _ _ => False,fun _ => ()⟩

theorem first_valid (e : ∀ x y, π x = π y) : TapeOK (FirstTape X B) F π := by
  refine ⟨⟨fun _ p => p.elim,fun _ _ _ p => p.elim,
    fun x y p => (p (Subsingleton.elim _ _)).elim⟩,
    ⟨⟨fun _ p => p.elim,fun _ _ p => p.elim⟩,fun _ _ _ p => p.elim⟩,
    fun _ _ p => p.elim,fun x y => iff_of_true rfl (e x y),fun _ _ _ p => p.elim,?_⟩
  exact fun _ x y => iff_of_false (fun ⟨_,_,p,_⟩ => p.elim) (fun z => z.1.1 (e x y))

theorem first_width (d : ℕ) :
    CanFinish (FirstTape X B).before (TapeSupport (FirstTape X B) F π) d :=
  fun _ _ _ _ _ _ _ _ e => .last (fun x y => (e x y).mpr (Subsingleton.elim _ _))

/-- Each split gives every old position a fixed-size interval. Blank
positions are harmless for the reader. This variant uses no size estimate. -/
theorem contraction_tape (h : Contracts F d π) :
    ∃ (W : Type) (_ : Finite W) (_ : Nonempty W) (A : Tape X B W),
      TapeOK A F π ∧ CanFinish A.before (TapeSupport A F π) (StampWidth d) := by
  induction h with
  | last e => exact ⟨Unit,inferInstance,inferInstance,_,first_valid e,first_width _⟩
  | @merge π r a b ne live other tail ih =>
    obtain ⟨W,fin,pos,A,g,m⟩ := ih
    have w := pending_bound tail
    obtain ⟨P⟩ := plan_ports a b w
    exact ⟨Stamp W d,inferInstance,inferInstance,SplitTape A P,split_valid g,split_width g w m⟩

theorem tape_word (h : TwinWidthLE F d) :
    ∃ (W : Type) (_ : Finite W) (_ : Nonempty W) (A : Tape X B W),
      StrictLine A.before ∧ IsMatchingGraph A.edge ∧
      TwinWidthLE (JointGraphTable A.edge A.before) (StampWidth d) ∧ Injective A.loc ∧
      ∀ i x y, x ≠ y → (TapeRead A i x y ↔ F i x y) := by
  obtain ⟨W,fin,pos,A,g,m⟩ := contraction_tape h
  let _ := Fintype.ofFinite W
  refine ⟨W,fin,pos,A,g.line,g.matching,m W A.edge A.before id id g.matching.1
    ⟨fun _ _ _ => Iff.rfl,fun _ _ e => .inr (.inl e)⟩ (fun _ _ => Iff.rfl),
    fun _ _ e => (g.parts _ _).mp e,?_⟩
  intro i x y ne
  have flat (u v : X) : FlatCell F id u v := by
    intro j a b c w p q r s
    change a = u at p
    change b = v at q
    change c = u at r
    change w = v at s
    rw [p,q,r,s]
  exact (g.correct i x y).trans (and_iff_right ⟨ne,flat _ _,flat _ _⟩)

end
end SparseFO
