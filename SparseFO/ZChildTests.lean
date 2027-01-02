module
public import SparseFO.ZDeletedPaths

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {P : Type} {q i j : ℕ} {U V : Finset ℕ} {G : Canvas P} {C : G.X → Prop}
    {D : Finset G.X} {ρ : ℕ → Option G.X}

/-- Names in the working palette stand for frozen columns. A finite test
mentions only finitely many such columns. -/
def childCanvas (G : Canvas P) (C : G.X → Prop) (D : Finset G.X) : Canvas (G.X → Prop) :=
  ⟨G.X,G.E,G.simple,fun v => C v ∧ v ∉ D,id⟩

def freeAfter {X : Type} (ρ : ℕ → Option X) (U : Finset ℕ) := U.filter fun i => (ρ i).isNone

def restore {X : Type} (ρ : ℕ → Option X) (a : ℕ → X) (i : ℕ) := (ρ i).getD (a i)

def ChildTest (G : Canvas P) (C : G.X → Prop) (D : Finset G.X) (q : ℕ) (V : Finset ℕ)
    (p : (ℕ → G.X) → Prop) :=
  ∃ T, Budget (InputInk (G.X → Prop)) q V T ∧ ∀ a, Full T (childCanvas G C D) a ↔ p a

variable {p f : (ℕ → G.X) → Prop}

theorem child_weaken (b : ChildTest G C D q U p) (sub : U ⊆ V) : ChildTest G C D q V p := by
  obtain ⟨T,h,e⟩ := b
  exact ⟨T,.enlarge sub h,e⟩

theorem child_congr (b : ChildTest G C D q U p) (e : ∀ a, p a ↔ f a) : ChildTest G C D q U f := by
  rw [show f = p from funext fun a => propext (e a).symm]; exact b

theorem child_neg (b : ChildTest G C D q U p) : ChildTest G C D q U (fun a => ¬p a) := by
  obtain ⟨T,h,e⟩ := b
  exact ⟨_,.neg h,fun a => not_congr (e a)⟩

theorem child_and (b : ChildTest G C D q U p) (t : ChildTest G C D q U f) :
    ChildTest G C D q U (fun a => p a ∧ f a) := by
  obtain ⟨_,h,e⟩ := b
  obtain ⟨_,j,g⟩ := t
  exact ⟨_,budget_and h j,fun a => and_congr (e a) (g a)⟩

theorem child_or (b : ChildTest G C D q U p) (t : ChildTest G C D q U f) :
    ChildTest G C D q U (fun a => p a ∨ f a) :=
  child_congr (child_neg (child_and (child_neg b) (child_neg t))) (by intro a; tauto)

theorem child_all {I : Type} [Finite I] {g : I → (ℕ → G.X) → Prop}
    (b : ∀ i, ChildTest G C D q U (g i)) : ChildTest G C D q U (fun a => ∀ i, g i a) := by
  unfold ChildTest at b
  choose T h e using b
  exact ⟨_,.all h,fun a => forall_congr' fun i => e i a⟩

theorem child_some {I : Type} [Finite I] {g : I → (ℕ → G.X) → Prop}
    (b : ∀ i, ChildTest G C D q U (g i)) : ChildTest G C D q U (fun a => ∃ i, g i a) :=
  child_congr (child_neg (child_all (g := fun i a => ¬g i a) (fun i => child_neg (b i))))
    (by intro a; simp)

theorem child_constant (b : Prop) : ChildTest G C D q U (fun _ => b) :=
  ⟨_,budget_constant _ b,fun _ => Iff.rfl⟩

theorem child_mark (h : i ∈ U) (f : G.X → Prop) : ChildTest G C D q U (fun a => f (a i)) :=
  ⟨_,.enlarge (singleton_subset_iff.mpr h) (.mark (M := fun W => W.color f) ⟨f,rfl⟩),fun _ => Iff.rfl⟩

theorem free_after (h : i ∈ U) (e : ρ i = none) : i ∈ freeAfter ρ U :=
  mem_filter.mpr ⟨h,by simp [e]⟩

theorem child_unary (ρ : ℕ → Option G.X) (i : ℕ) (f : G.X → Prop) :
    ChildTest G C D q (freeAfter ρ {i}) (fun a => f (restore ρ a i)) := by
  unfold restore
  cases e : ρ i with
  | some x => exact child_constant (f x)
  | none => exact child_mark (free_after (by simp) e) _

theorem child_pair (ρ : ℕ → Option G.X) (i j : ℕ) (f : G.X → G.X → Prop)
    (b : ChildTest G C D q {i,j} (fun a => f (a i) (a j))) :
    ChildTest G C D q (freeAfter ρ {i,j}) (fun a => f (restore ρ a i) (restore ρ a j)) := by
  unfold restore
  cases e : ρ i <;> cases g : ρ j
  · exact child_weaken b (insert_subset (free_after (by simp) e)
      (singleton_subset_iff.mpr (free_after (by simp) g)))
  · exact child_mark (free_after (by simp) e) (fun x => f x _)
  · exact child_mark (free_after (by simp) g) (f _)
  rename_i x y; exact child_constant (f x y)

theorem child_dist {d : ℕ} (le : d ≤ Span q) (i j : ℕ) :
    ChildTest G C D q {i,j} (fun a => Within G.E C (a i) d (a j)) := by
  refine child_congr (child_or ⟨_,.dist le,fun _ => Iff.rfl⟩ ?_)
    (fun a => (saved_distance G.simple D).symm)
  apply child_some
  intro z
  apply child_some
  intro t
  exact child_and (child_mark (by simp) (fun x => Within G.E C x t.val z.val))
    (child_mark (by simp) (fun x => Within G.E C x (d-t.val) z.val))

end
end SparseFO
