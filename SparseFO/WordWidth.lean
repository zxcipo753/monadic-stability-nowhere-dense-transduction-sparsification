module
public import SparseFO.SplitDeclarations

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Y W V I : Type} {O S : W → W → Prop} {T R : V → V → Prop}
  {p : V → W} {k d : ℕ}

def LocalSupport (S : W → W → Prop) (k : ℕ) :=
  ∀ a, ∃ s : Finset W, s.card ≤ k ∧ a ∈ s ∧ ∀ b, S a b → b ∈ s

def RespectsWord (O S : W → W → Prop) (G L : Y → Y → Prop) (q : Y → W) :=
  (∀ x y, q x ≠ q y → (L x y ↔ O (q x) (q y))) ∧ ∀ x y, G x y → S (q x) (q y)

def ByImage (q : Y → W) (x y : Y) := q x = q y

/-- Every further refinement whose edges project into the specified
support can finish its contraction once the fibers have coalesced. -/
def CanFinish (O S : W → W → Prop) (d : ℕ) :=
  ∀ (Y : Type) [Fintype Y] (G L : Y → Y → Prop) (q : Y → W) (π : Y → Y),
    Simple G → RespectsWord O S G L q → (∀ x y, π x = π y ↔ q x = q y) →
      Contracts (JointGraphTable G L) d π

theorem image_budget {A Z : Type} (f : A → Z) (v : A → V) (s : Finset Z)
    (h : ∀ x y, f x = f y → v x = v y) :
    ∃ r : Finset V, r.card ≤ s.card ∧ ∀ x, f x ∈ s → v x ∈ r := by
  let u := s.filter fun z => ∃ x, f x = z
  choose g hg using fun i : ↥u => (mem_filter.mp i.property).2
  refine ⟨u.attach.image (v ∘ g),card_image_le.trans ?_,?_⟩
  · rw [card_attach]; exact card_filter_le _ _
  intro x m
  let z : ↥u := ⟨f x,mem_filter.mpr ⟨m,x,rfl⟩⟩
  exact mem_image.mpr ⟨z,mem_attach _ _,h _ _ (hg z)⟩

theorem supported_red [Fintype I] {G L : Y → Y → Prop} {q : Y → W} {π : Y → Y}
    (near : LocalSupport S k) (g : Simple G) (r : RespectsWord O S G L q)
    (key : Y → I) (e : ∀ x y, q x = q y → key x = key y → π x = π y)
    (h : Inside π (ByImage q)) (bd : k * Fintype.card I ≤ d) :
    Nonempty (RedMap (JointGraphTable G L) d π) := by
  apply red_from_live
  intro a
  by_cases m : a ∈ Set.range π
  · obtain ⟨u,rfl⟩ := m
    obtain ⟨s,c,b,f⟩ := near (q u)
    obtain ⟨z,t,i⟩ := image_budget (fun x => (q x,key x)) π (s ×ˢ univ)
      (fun x y l => e x y (congrArg Prod.fst l) (congrArg Prod.snd l))
    rw [card_product,card_univ] at t
    refine ⟨z,t.trans ((Nat.mul_le_mul_right _ c).trans bd),?_⟩
    intro x y v w hx hv hy no j
    have n : q y ∉ s := fun a => no (i y (mem_product.mpr ⟨a,mem_univ _⟩))
    have ax : q x = q u := h _ _ hx
    have av : q v = q u := h _ _ hv
    have ay : q y = q w := h _ _ hy
    have nx : q x ≠ q y := fun l => n (by rw [← l,ax]; exact b)
    have nv : q v ≠ q w := by rw [av,← ay,← ax]; exact nx
    cases j
    · have no1 : ¬ G x y := fun l => n (f _ (ax ▸ r.2 _ _ l))
      have no2 : ¬ G v w := fun l => n (f _ (by rw [← av,ay]; exact r.2 _ _ l))
      exact ⟨iff_of_false no1 no2,iff_of_false (fun l => no1 (g.2 _ _ l)) (fun l => no2 (g.2 _ _ l))⟩
    simp only [JointGraphTable,↓reduceIte,r.1 _ _ nx,r.1 _ _ nv,r.1 _ _ nx.symm,
      r.1 _ _ nv.symm,ax,av,ay,and_self]
  exact ⟨∅,by simp,fun x _ _ _ v => (m ⟨x,v⟩).elim⟩

theorem support_step [Fintype I] (h : CanFinish O S d) (near : LocalSupport S k)
    (key : V → I) (uniq : ∀ x y, p x = p y → key x = key y → x = y)
    (lift : ∀ x y, p x ≠ p y → (T x y ↔ O (p x) (p y)))
    (map : ∀ x y, R x y → S (p x) (p y))
    (bd : k * Fintype.card I ≤ d) : CanFinish T R d := by
  intro Y _ G L q π g r e
  let z := p ∘ q
  have u : RespectsWord O S G L z := by
    refine ⟨fun x y n => (r.1 x y ?_).trans (lift _ _ n),fun x y a => map _ _ (r.2 _ _ a)⟩
    exact fun l => n (congrArg p l)
  have eq : Equivalence (ByImage z) :=
    ⟨fun _ => rfl,fun l => Eq.symm l,fun a b => Eq.trans a b⟩
  refine interpolate_parts eq (fun x y l => congrArg p ((e x y).mp l)) ?_
    (fun ρ a b => h Y G L z ρ g u (fun x y => ⟨a x y,b x y⟩))
  intro ρ a b
  exact supported_red near g u (key ∘ q) (fun x y l m => a x y ((e x y).mpr (uniq _ _ l m))) b bd

end
end SparseFO
