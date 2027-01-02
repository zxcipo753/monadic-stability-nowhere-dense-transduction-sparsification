module
public import SparseFO.Classes
public import SparseFO.Bounds
public import Mathlib.Data.Fintype.Sigma

@[expose] public section
namespace SparseFO

variable {X : Type} {c p : ℕ}

def Rich (u : X → ℕ) :=
  (∀ x, ∃ y, x ≠ y ∧ u x = u y) ∧ (∀ x, ∃ y, u x ≠ u y)

def EquivalenceInputs : Family 3 := fun _ R => ∃ u, R = ClassTriples u ∧ Rich u

def CompleteGaifman (R : Rel 3 X) :=
  ∀ x y : X, x ≠ y → ∃ t, R t ∧ (∃ i, t i = x) ∧ ∃ i, t i = y

def CliqueImage (dom : FO 2 c p 1) (rel : FO 2 c p 3) (R : Rel 3 X) :=
  ∃ (Y : Type) (_ : Finite Y) (M : Marks c p Y),
    ∃ e : X ≃ {v // Holds (GraphRel (· ≠ ·)) M dom (fun _ => v)},
      ∀ t, R t ↔ Holds (GraphRel (· ≠ ·)) M rel (fun i => (e (t i)).val)

abbrev TripleEnv (x y z : X) : Fin 3 → X := Fin.cons x (PairEnv y z)

theorem gaifman_full {R : Rel 3 X} (h : EquivalenceInputs X R) : CompleteGaifman R := by
  obtain ⟨u,rfl,inside,outside⟩ := h
  intro x y ne
  by_cases eq : u x = u y
  · obtain ⟨z,hz⟩ := outside y
    exact ⟨TripleEnv x y z,⟨ne,eq,hz⟩,⟨0,rfl⟩,1,rfl⟩
  obtain ⟨z,nz,ez⟩ := inside x
  exact ⟨TripleEnv x z y,⟨nz,ez,ez ▸ eq⟩,⟨0,rfl⟩,2,rfl⟩

theorem class_invariant {u : X → ℕ} (hu : Rich u) {g : Equiv.Perm X}
    (hg : Automorphism (ClassTriples u) g) (x y : X) :
    u x = u y ↔ u (g x) = u (g y) := by
  by_cases h : x = y
  · simp [h]
  constructor
  · intro eq
    obtain ⟨z,hz⟩ := hu.2 y
    exact ((hg (TripleEnv x y z)).mpr ⟨h,eq,hz⟩).2.1
  · intro eq
    obtain ⟨z,hz⟩ := hu.2 (g y)
    obtain ⟨w,rfl⟩ := g.surjective z
    exact ((hg (TripleEnv x y w)).mp ⟨g.injective.ne h,eq,hz⟩).2.1

abbrev CliqueColors (c p : ℕ) := Fin c × (Fin c → Fin p → Bool)

theorem clique_orbit {R : Rel 3 X} {dom : FO 2 c p 1} {rel : FO 2 c p 3}
    (h : CliqueImage dom rel R) :
    ∃ color : X → CliqueColors c p, ∀ x y, color x = color y →
      ∃ g : Equiv.Perm X, Automorphism R g ∧ g x = y := by
  classical
  obtain ⟨Y,_,M,e,he⟩ := h
  let m := fun z t => M (t,z)
  let v := fun x => (e x).val
  refine ⟨fun x => ((v x).1,m (v x).2),?_⟩
  intro x y eq
  obtain ⟨tag,vec⟩ := Prod.mk.inj eq
  let s := Equiv.swap (v x).2 (v y).2
  have hs : Automorphism (GraphRel (· ≠ ·)) s := fun _ => s.injective.ne_iff
  have hm : ∀ z, M (LiftCopy c s z) = M z :=
    fun z => congrFun (swap_color m vec z.2) z.1
  let P := fun z => Holds (GraphRel (· ≠ ·)) M dom (fun _ => z)
  have hp (z) : P z ↔ P (LiftCopy c s z) :=
    (holds_invariant s hs hm dom (fun _ => z)).symm
  let g := (e.trans (Equiv.subtypeEquiv (LiftCopy c s) hp)).trans e.symm
  have act (z) : v (g z) = LiftCopy c s (v z) := by
    simp [v,g]
  refine ⟨g,?_,?_⟩
  · intro t
    rw [he,he]
    have E : (fun i => (e ((g ∘ t) i)).val) = LiftCopy c s ∘ (fun i => (e (t i)).val) :=
      funext fun i => act (t i)
    rw [E]
    exact holds_invariant s hs hm rel _
  · apply e.injective
    apply Subtype.ext
    exact (act x).trans (Prod.ext tag (Equiv.swap_apply_left _ _))

abbrev UnequalBlocks (s : ℕ) := Σ i : Fin (s+2), Fin (i.val+2)

def IndexBlock {s : ℕ} (x : UnequalBlocks s) : ℕ := x.1.val

theorem blocks_rich (s : ℕ) : Rich (@IndexBlock s) := by
  constructor
  · rintro ⟨i,j⟩
    by_cases h : j = 0
    · subst j
      exact ⟨⟨i,1⟩,by simp,rfl⟩
    exact ⟨⟨i,0⟩,by simpa using h,rfl⟩
  · rintro ⟨i,j⟩
    by_cases h : i.val = 0
    · exact ⟨⟨1,0⟩,by simp [IndexBlock,h]⟩
    exact ⟨⟨0,0⟩,h⟩

theorem fiber_size {s : ℕ} (i : Fin (s+2)) :
    Nat.card {x : UnequalBlocks s // IndexBlock x = i.val} = i.val+2 := by
  let e : Fin (i.val+2) → {x : UnequalBlocks s // IndexBlock x = i.val} :=
    fun j => ⟨⟨i,j⟩,rfl⟩
  have h : Function.Bijective e := by
    constructor
    · intro a b eq
      have h' : (⟨i,a⟩ : UnequalBlocks s) = ⟨i,b⟩ := congrArg Subtype.val eq
      exact eq_of_heq (Sigma.mk.inj h').2
    · rintro ⟨⟨k,j⟩,hk⟩
      have : k = i := Fin.ext hk
      subst k
      exact ⟨j,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective e h),Nat.card_eq_fintype_card,Fintype.card_fin]

theorem no_clique_cover (dom : FO 2 c p 1) (rel : FO 2 c p 3) :
    ∃ (X : Type) (_ : Finite X) (R : Rel 3 X), EquivalenceInputs X R ∧ ¬ CliqueImage dom rel R := by
  let s := Fintype.card (CliqueColors c p)
  refine ⟨UnequalBlocks s,inferInstance,ClassTriples IndexBlock,
    ⟨IndexBlock,rfl,blocks_rich s⟩,?_⟩
  intro cover
  obtain ⟨color,hcolor⟩ := clique_orbit cover
  let a : Fin (s+2) → UnequalBlocks s := fun i => ⟨i,0⟩
  have collide : ∃ i j, i ≠ j ∧ color (a i) = color (a j) := by
    by_contra! h
    have hi : Function.Injective (color ∘ a) :=
      fun {i j} eq => Classical.byContradiction fun ne => h i j ne eq
    have hc := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fin] at hc
    change s + 2 ≤ s at hc
    omega
  obtain ⟨i,j,ne,eq⟩ := collide
  obtain ⟨g,hg,act⟩ := hcolor (a i) (a j) eq
  have hf (x : UnequalBlocks s) : IndexBlock x = i.val ↔ IndexBlock (g x) = j.val := by
    have h := class_invariant (blocks_rich s) hg x (a i)
    rw [act] at h
    exact h
  have hc := Nat.card_congr (Equiv.subtypeEquiv (p := fun x => IndexBlock x = i.val)
    (q := fun x => IndexBlock x = j.val) g hf)
  rw [fiber_size,fiber_size] at hc
  exact ne (Fin.ext (Nat.add_right_cancel hc))

theorem gaifman_obstruction :
    MonadicallyStable EquivalenceInputs ∧
    (∀ X R, EquivalenceInputs X R → CompleteGaifman R) ∧
    ∀ c p (dom : FO 2 c p 1) (rel : FO 2 c p 3),
      ∃ (X : Type) (_ : Finite X) (R : Rel 3 X), EquivalenceInputs X R ∧
        ¬ CliqueImage dom rel R := by
  refine ⟨classes_stable _ ?_,fun _ _ h => gaifman_full h,fun _ _ => no_clique_cover⟩
  rintro X R ⟨u,h,_⟩
  exact ⟨u,h⟩

end SparseFO
