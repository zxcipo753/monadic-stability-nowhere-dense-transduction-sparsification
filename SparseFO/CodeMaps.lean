module
public import SparseFO.JointMarking
public import SparseFO.Preparation

@[expose] public section
open Filter Function Finset
open scoped Classical
namespace SparseFO

/-- Equality and atomic tests for a fixed tuple interpretation. -/
structure CodeTests (L T : ℕ → Type) (A : Type) where
  eq : Bare L (A ⊕ A)
  atom : ∀ n, T n → Bare L (Fin n × A)

variable {L T : ℕ → Type} {W X I J P A : Type}
    {D : StructureOn L W} {E : StructureOn T X} {f : (A → W) → X}
    {s : CodeTests L T A} {B : Set W} {M : Set X}

def Decoded (f : (A → W) → X) (v : I × A → W) : I → X :=
  fun i => f fun a => v (i,a)

structure RealizesCodes (s : CodeTests L T A) (D : StructureOn L W)
    (E : StructureOn T X) (f : (A → W) → X) : Prop where
  onto : Surjective f
  eq : ∀ a b, Interp D s.eq (Sum.elim a b) ↔ f a = f b
  atom : ∀ n r v, Interp D (s.atom n r) v ↔ E n r (Decoded f v)

theorem codes_kernel (h : RealizesCodes s D E f) (B : Set W) :
    BinaryOver D B (fun a b => f a = f b) := by
  apply over_congr (bare_over D s.eq B)
  intro v
  convert h.eq (v ∘ Sum.inl) (v ∘ Sum.inr) using 2
  funext i; cases i <;> rfl

variable [Finite A]

theorem codes_mark (h : RealizesCodes s D E f)
    (base : ∀ x ∈ M, ∃ a, InBase B a ∧ f a = x)
    (m : Finset X) (sub : ↑m ⊆ M) :
    Over D B (fun a => f a ∈ m) := by
  have one (x : ↥m) : Over D B (fun a => x.val = f a) := by
    obtain ⟨v,hv,e⟩ := base x (sub x.property)
    exact over_congr (over_fix (codes_kernel h B) id hv) fun a => by
      change f v = f a ↔ _
      rw [e]
  apply over_congr (over_not (over_all fun i => over_not (one i)))
  intro a
  constructor
  · contrapose!
    rintro g ⟨x,hx⟩ rfl
    exact g hx
  exact fun g k => k ⟨_,g⟩ rfl

theorem codes_sat (h : RealizesCodes s D E f)
    (base : ∀ x ∈ M, ∃ a, InBase B a ∧ f a = x)
    (p : RealFO T P I) (m : P → Finset X) (sub : ∀ i, ↑(m i) ⊆ M) :
    Over D B fun v => RealSat E p m (Decoded f v) := by
  induction p with
  | eq i j => exact over_slice (codes_kernel h B) (Prod.mk i) (Prod.mk j)
  | atom r g =>
    exact over_pre (over_congr (bare_over D (s.atom _ r) B) (h.atom _ r)) (Prod.map g id)
  | mark i j => exact over_pre (codes_mark h base (m i) (sub i)) (Prod.mk j)
  | neg _ ih => exact over_not (ih m sub)
  | conj _ _ ih jh => exact over_and (ih m sub) (jh m sub)
  | allOf _ ih => exact over_all fun i => ih i m sub
  | @ex P I J _ p ih =>
    let g : (J ⊕ I) × A → (J × A) ⊕ (I × A) :=
      fun z => Sum.elim (fun i => .inl (i,z.2)) (fun j => .inr (j,z.2)) z.1
    apply over_congr (over_ex (over_pre (ih m sub) g))
    intro v
    have eq (u : J × A → W) :
        Decoded f (Sum.elim u v ∘ g) = Sum.elim (Decoded f u) (Decoded f v) := by
      funext i; cases i <;> rfl
    change (∃ u, RealSat E p m (Decoded f (Sum.elim u v ∘ g))) ↔
      ∃ x, RealSat E p m (Sum.elim x (Decoded f v))
    simp only [eq]
    constructor
    · exact fun ⟨u,e⟩ => ⟨_,e⟩
    rintro ⟨x,e⟩
    choose u hu using fun j => h.onto (x j)
    refine ⟨fun z => u z.1 z.2,?_⟩
    rwa [show Decoded f (fun z : J × A => u z.1 z.2) = x from funext hu]
  | subst t g _ ih => exact over_pre (ih (m ∘ t) (fun i => sub (t i))) (Prod.map g id)

theorem codes_over (h : RealizesCodes s D E f)
    (base : ∀ x ∈ M, ∃ a, InBase B a ∧ f a = x)
    {R : (I → X) → Prop} (e : Over E M R) :
    Over D B fun v => R (Decoded f v) := by
  obtain ⟨_,_,p,m,sub,t⟩ := e
  exact over_congr (codes_sat h base p m sub) (fun _ => t _)

end SparseFO
