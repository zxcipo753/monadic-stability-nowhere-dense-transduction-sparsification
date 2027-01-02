module
public import SparseFO.OrderedDichotomy

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X B : Type} {F : B → X → X → Prop} {π ρ : X → X} {x y u v a b : X} {d : ℕ}

def Settled (F : B → X → X → Prop) (π : X → X) (x y : X) :=
  π x ≠ π y ∧ FlatCell F π (π x) (π y) ∧ FlatCell F π (π y) (π x)

def Declared (F : B → X → X → Prop) (π ρ : X → X) (x y : X) :=
  Settled F π x y ∧ ¬ Settled F ρ x y

theorem settled_flip (e : Settled F π x y) : Settled F π y x :=
  ⟨e.1.symm,e.2.2,e.2.1⟩

theorem declare_flip (e : Declared F π ρ x y) : Declared F π ρ y x :=
  ⟨settled_flip e.1,fun g => e.2 (settled_flip g)⟩

theorem settled_finer (g : Coarsens π ρ) (e : Settled F ρ x y) : Settled F π x y := by
  have flat (a b) (h : FlatCell F ρ (ρ a) (ρ b)) : FlatCell F π (π a) (π b) :=
    fun j _ _ _ _ s t m n => h j _ _ _ _ (g _ _ s) (g _ _ t) (g _ _ m) (g _ _ n)
  exact ⟨fun v => e.1 (g _ _ v),flat _ _ e.2.1,flat _ _ e.2.2⟩

theorem settled_constant (e : Settled F π x y) (p : π x = π u) (q : π y = π v) (i : B) :
    Settled F π u v ∧ (F i x y ↔ F i u v) :=
  ⟨by unfold Settled; rw [← p,← q]; exact e,e.2.1 i _ _ _ _ rfl rfl p.symm q.symm⟩

def PendingBound (F : B → X → X → Prop) (π : X → X) (d : ℕ) :=
  ∀ i, ∃ s : Finset X, s.card ≤ d+1 ∧ ∀ x y, π x = i → ¬ Settled F π x y → π y ∈ s

theorem pending_bound (h : Contracts F d π) : PendingBound F π d := by
  cases h with
  | last e =>
    exact fun i => ⟨{i},by simp,fun x y g _ => mem_singleton.mpr ((e y x).trans g)⟩
  | merge r =>
    refine fun i => ⟨r.near i,r.degree i,?_⟩
    rintro x y rfl e
    by_contra q
    exact e ⟨fun g => q (g ▸ r.self _),r.flat _ _ q⟩

def SplitSide (π : X → X) (a x : X) : Fin 2 := if π x = a then 1 else 0

theorem side_label (h : Fuse a b π x = Fuse a b π y)
    (e : SplitSide π a x = SplitSide π a y) : π x = π y := by
  unfold SplitSide at e
  unfold Fuse at h
  split at e <;> split at e <;> grind

def PortCount (d : ℕ) := 2*(d+1)

structure PortPlan (F : B → X → X → Prop) (π ρ : X → X) (d : ℕ) where
  number : X → X → Fin (PortCount d)
  same : ∀ x y u v, π x = π u → π y = π v → number x y = number u v
  unique : ∀ x y u v, Declared F π ρ x y → Declared F π ρ u v →
    π x = π u → number x y = number u v → π y = π v

theorem plan_ports (a b : X) (h : PendingBound F (Fuse a b π) d) :
    Nonempty (PortPlan F π (Fuse a b π) d) := by
  let ρ := Fuse a b π
  choose s hs using h
  let rank := fun i (z : X) => if e : z ∈ s i then
    Fin.castLE (show Fintype.card ↥(s i) ≤ d+1 by simpa using (hs i).1)
      (Fintype.equivFin ↥(s i) ⟨z,e⟩) else (0 : Fin (d+1))
  have inj (i) (z w : X) (p : z ∈ s i) (q : w ∈ s i) (e : rank i z = rank i w) : z = w := by
    simp only [rank,p,q,↓reduceDIte] at e
    exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.castLE_injective _ e))
  let code : Fin 2 × Fin (d+1) ≃ Fin (PortCount d) :=
    Fintype.equivFinOfCardEq (by simp [PortCount])
  let f := fun x y => code (SplitSide π a y,rank (ρ x) (ρ y))
  have g : Coarsens π ρ := fuse_coarsens _ _ _
  refine ⟨⟨f,?_,?_⟩⟩
  · intro x y u v p q
    simp only [f,SplitSide,q,g _ _ p,g _ _ q]
  intro x y u v e l p q
  obtain ⟨r,m⟩ := Prod.mk.inj (code.injective q)
  have w := g _ _ p
  exact side_label (inj (ρ x) _ _ ((hs _).2 x y rfl e.2)
    ((hs _).2 u v w.symm l.2) (by rw [← w] at m; exact m)) r

end
end SparseFO
