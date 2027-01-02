module
public import SparseFO.WidthMatrices
public import SparseFO.MatchingCover

@[expose] public section
open Function
open scoped Classical
namespace SparseFO
variable {L : ℕ → Type} {X B : Type} {π : X → X} {O : X → X → Prop}
  {F : B → X → X → Prop} {d : ℕ}

def StrictLine (O : X → X → Prop) :=
  (∀ x, ¬ O x x) ∧ (∀ x y z, O x y → O y z → O x z) ∧
  ∀ x y, x ≠ y → O x y ∨ O y x

def WithLine (F : B → X → X → Prop) (O : X → X → Prop) : Option B → X → X → Prop
  | none => O
  | some j => F j

structure PartOrder (π : X → X) (O : X → X → Prop) : Prop where
  fixed : ∀ x y u v, π x = π u → π y = π v → (O x y ↔ O u v)
  sep : ∀ x y, O x y → π x ≠ π y
  trans : ∀ x y z, O x y → O y z → O x z
  total : ∀ x y, π x ≠ π y → O x y ∨ O y x

theorem refine_order {a b : X} (h : PartOrder (Fuse a b π) O) :
    ∃ R, PartOrder π R ∧ ∀ x y, Fuse a b π x ≠ Fuse a b π y → (R x y ↔ O x y) := by
  let R := fun x y => O x y ∨ π x = a ∧ π y = b ∧ a ≠ b
  have same (x y : X) (e : π x = π y) : Fuse a b π x = Fuse a b π y := by simp [Fuse,e]
  have pair (x y : X) (e : π x = a) (t : π y = b) : Fuse a b π x = Fuse a b π y :=
    by simp [Fuse,e,t]
  refine ⟨R,⟨?_,?_,?_,?_⟩,?_⟩
  · intro x y u v p q
    exact or_congr (h.fixed _ _ _ _ (same _ _ p) (same _ _ q)) (by rw [p,q])
  · rintro x y (t|⟨p,q,u⟩) e
    · exact h.sep _ _ t (same _ _ e)
    exact u (p.symm.trans (e.trans q))
  · rintro x y z (p|⟨u,v,w⟩) (q|⟨c,e,f⟩)
    · exact .inl (h.trans _ _ _ p q)
    · exact .inl ((h.fixed x y x z rfl (pair _ _ c e)).mp p)
    · exact .inl ((h.fixed x z y z (pair _ _ u v) rfl).mpr q)
    exact (w (c.symm.trans v)).elim
  · intro x y ne
    by_cases g : Fuse a b π x = Fuse a b π y
    · unfold Fuse at g
      unfold R
      split at g <;> split at g <;> grind
    exact (h.total x y g).imp Or.inl Or.inl
  intro x y ne
  exact ⟨fun t => t.resolve_right fun e => ne (pair _ _ e.1 e.2.1),Or.inl⟩

theorem ordered_red (r : RedMap F d π) (h : PartOrder π O)
    (R : X → X → Prop) (e : ∀ x y, π x ≠ π y → (R x y ↔ O x y)) :
    Nonempty (RedMap (WithLine F R) d π) := by
  have step (a b) (ne : a ≠ b) (t : FlatCell F π a b) : FlatCell (WithLine F R) π a b := by
    rintro (_|j) x y z w p q l m
    · exact (e x y (by grind)).trans ((h.fixed x y z w (p.trans l.symm)
        (q.trans m.symm)).trans (e z w (by grind)).symm)
    exact t j x y z w p q l m
  refine ⟨⟨r.near,r.self,r.degree,fun a b u => ?_⟩⟩
  have ne : a ≠ b := fun g => u (g ▸ r.self a)
  exact ⟨step a b ne (r.flat _ _ u).1,step b a ne.symm (r.flat _ _ u).2⟩

theorem order_parts (h : Contracts F d π) :
    ∃ O, PartOrder π O ∧ ∀ R, (∀ x y, π x ≠ π y → (R x y ↔ O x y)) →
      Contracts (WithLine F R) d π := by
  induction h with
  | last one =>
    exact ⟨fun _ _ => False,⟨fun _ _ _ _ _ _ => Iff.rfl,fun _ _ => False.elim,
      fun _ _ _ => False.elim,fun x y t => (t (one x y)).elim⟩,fun _ _ => .last one⟩
  | @merge π r a b ne g t _ ih =>
    obtain ⟨O,hO,w⟩ := ih
    obtain ⟨Q,hQ,u⟩ := refine_order hO
    refine ⟨Q,hQ,fun R e =>
      .merge (ordered_red r hQ R e).some a b ne g t (w R ?_)⟩
    intro x y f
    exact (e x y (fun s => f (by simp [Fuse,s]))).trans (u x y f)

theorem compatible_line (h : TwinWidthLE F d) :
    ∃ O, StrictLine O ∧ TwinWidthLE (WithLine F O) d := by
  obtain ⟨O,t,w⟩ := order_parts h
  exact ⟨O,⟨fun x u => t.sep _ _ u rfl,t.trans,t.total⟩,w _ (fun _ _ _ => Iff.rfl)⟩

abbrev LineLang (L : ℕ → Type) (n : ℕ) := L n ⊕ (Fin n × Fin n)
def LineData (D : StructureOn L X) (O : X → X → Prop) : StructureOn (LineLang L) X :=
  fun n r v => Sum.elim (fun j => D n j v) (fun ij => O (v ij.1) (v ij.2)) r

theorem line_basis {D : StructureOn L X} (h : BinaryBasis D F) (O : X → X → Prop) :
    BinaryBasis (LineData D O) (WithLine F O) := by
  rintro n (j|⟨i,l⟩)
  · rcases h n j with t|t|⟨i,l,b,g⟩
    · exact .inl t
    · exact .inr (.inl t)
    exact .inr (.inr ⟨i,l,some b,g⟩)
  exact .inr (.inr ⟨i,l,none,fun _ => Iff.rfl⟩)

def JointLines (K : Structures L) :=
  ∃ H : Structures (LineLang L), MonadicallyDependent H ∧
    ∀ X D, K X D → ∃ O, StrictLine O ∧ H X (LineData D O)

theorem width_lines {K : Structures L} (bd : WidthClass K d) : JointLines K := by
  let H : Structures (LineLang L) := fun X E =>
    ∃ (B : Type) (F : B → X → X → Prop), BinaryBasis E F ∧ TwinWidthLE F d
  refine ⟨H,width_dependent (d := d) (fun _ _ h => h),?_⟩
  intro X D h
  obtain ⟨B,F,t,g⟩ := bd X D h
  obtain ⟨O,l,w⟩ := compatible_line g
  exact ⟨O,l,_,_,line_basis t O,w⟩

def JointGraphTable (E O : X → X → Prop) (b : Bool) := if b then O else E

theorem joint_width_dependent {K : GraphOrderClass}
    (bd : ∀ X E O, K X E O → TwinWidthLE (JointGraphTable E O) d) :
    MonadicallyDependent (OrderedClass K) := by
  apply width_dependent (d := d)
  rintro X _ ⟨E,O,t,rfl⟩
  exact ⟨_,_,fun _ s => .inr (.inr ⟨s.2.1,s.2.2,s.1,fun _ => Iff.rfl⟩),bd _ _ _ t⟩

end SparseFO
