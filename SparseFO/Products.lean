module
public import SparseFO.Dichotomy

@[expose] public section
open Filter
namespace SparseFO

variable {L : ℕ → Type} {X I J H V : Type} {D : StructureOn L X} {M : Set X}
  {K : Structures L} {a : I → X} {b : J → X}
  {P : Ultrafilter (I → X)} {Q : Ultrafilter (J → X)}

theorem marginal {a : I → X} (h : Traces D M a P) (f : H → I) :
    Traces D M (a ∘ f) (P.map (fun x => x ∘ f)) := by
  constructor
  · rw [Ultrafilter.coe_map,eventually_map]
    exact h.1.mono fun _ hx i => hx (f i)
  intro R hr
  rw [Ultrafilter.coe_map,eventually_map]
  exact h.2 _ (over_pre hr f)

theorem independent_pre (h : IndependentOver D M a b) (f : H → I) (g : V → J) :
    IndependentOver D M (a ∘ f) (b ∘ g) := by
  obtain ⟨P,Q,hp,hq,ht⟩ := h
  refine ⟨_,_,marginal hp f,marginal hq g,?_⟩
  intro R hr
  simp only [Ultrafilter.coe_map,eventually_map]
  exact ht (fun x y => R (x ∘ f) (y ∘ g)) (over_pre hr (Sum.map f g))

theorem product_inner [Finite I] (hp : Traces D M a P) (hq : Traces D M b Q)
    {R : (I → X) → (J → X) → Prop} (hr : BinaryOver D M R) :
    Mean P (fun x => Mean Q (R x)) ↔ Mean P (fun x => R x b) :=
  eventually_congr (hp.1.mono fun x hx =>
    (hq.2 (R x) (over_fix hr id hx)).symm)

theorem product_unique [Finite I] [Finite J] (low : SingletonBounds K) (mem : K X D)
    (ind : IndependentOver D M a b) (hp : Traces D M a P) (hq : Traces D M b Q) :
    ProductType D M a b P Q := by
  obtain ⟨U,V,hu,hv,prod⟩ := ind
  intro R hr
  calc
    R a b ↔ Mean U (fun x => Mean V (R x)) := prod _ hr
    _ ↔ Mean U (fun x => R x b) := product_inner hu hv hr
    _ ↔ Mean U (fun x => Mean Q (R x)) := (product_inner hu hq hr).symm
    _ ↔ Mean Q (fun y => Mean U (fun x => R x y)) := swap_mean low mem _ _ hr
    _ ↔ Mean Q (fun y => R a y) := product_inner hq hu (binary_flip hr)
    _ ↔ Mean Q (fun y => Mean P (fun x => R x y)) := (product_inner hq hp (binary_flip hr)).symm
    _ ↔ Mean P (fun x => Mean Q (R x)) := (swap_mean low mem _ _ hr).symm

theorem substitute_left [Finite I] [Finite J] (low : SingletonBounds K) (mem : K X D)
    (ind : IndependentOver D M a b) (hp : Traces D M a P)
    {R : (I → X) → (J → X) → Prop} (hr : BinaryOver D M R) :
    R a b ↔ Mean P (fun x => R x b) := by
  obtain ⟨_,_,_,hq,_⟩ := id ind
  exact ((product_unique low mem ind hp hq) R hr).trans (product_inner hp hq hr)

theorem base_independent [Finite J] (el : ElementaryBase D M) (base : InBase M a) (b : J → X)
    [Finite I] : IndependentOver D M a b := by
  have h : Traces D M a (pure a) := by simp [Traces,base]
  by_contra fail
  obtain ⟨R,_,yes,no⟩ := lacks_trace el h fail
  exact no (by simpa [Mean] using yes)

theorem outside_dependent {x : X} (out : x ∉ M) :
    ¬ IndependentOver D M (fun _ : Unit => x) (fun _ : Unit => x) := by
  rintro ⟨P,Q,hp,hq,h⟩
  let R := fun a b : Unit → X => a () = b ()
  have over : BinaryOver D M R :=
    ⟨Empty,inferInstance,.eq (.inl ()) (.inr ()),Empty.elim,fun p => p.elim,fun _ => Iff.rfl⟩
  have hit := (product_inner hp hq over).mp ((h _ over).mp rfl)
  obtain ⟨a,ha,e⟩ := (hp.1.and hit).exists
  exact out ((show a () = x from e) ▸ ha ())

theorem over_split {Z : Type} {R : (J → X) → (H ⊕ I → X) → Prop}
    {u : (Z → X) → J → X} {v : (Z → X) → H ⊕ I → X}
    (h : Over D M (fun t => R (u t) (v t))) :
    Over D M (fun t => R (u t) (Sum.elim (v t ∘ Sum.inl) (v t ∘ Sum.inr))) := by
  have eq (t : Z → X) : Sum.elim (v t ∘ Sum.inl) (v t ∘ Sum.inr) = v t := by
    funext k
    cases k <;> rfl
  simp only [eq]
  exact h

/-- Regroup a triple using only substitutions at parameters in the base
and commutation for the remaining two real blocks. -/
theorem regroup [Finite I] [Finite J] (low : SingletonBounds K) (mem : K X D)
    (el : ElementaryBase D M) (z : X)
    (h : IndependentOver D M a (WithOne b z))
    (hb : IndependentOver D M b (fun _ : Unit => z)) :
    IndependentOver D M (WithOne a z) b := by
  obtain ⟨P,hp⟩ := traces_exist el a
  obtain ⟨Q,hq⟩ := traces_exist el b
  apply independent_symm low mem
  by_contra fail
  obtain ⟨R,hr,yes,no⟩ := lacks_trace el hq fail
  let F := fun (x : I → X) (y : J → X) => R y (WithOne x z)
  let s : J ⊕ (Unit ⊕ I) → I ⊕ (Unit ⊕ J) :=
    Sum.elim (fun j => .inr (.inr j)) (Sum.elim (fun u => .inr (.inl u)) Sum.inl)
  have main : Mean P (fun x => F x b) :=
    (substitute_left low mem h hp (R := fun x v => R (v ∘ Sum.inr)
      (Sum.elim (v ∘ Sum.inl) x)) (over_split (R := R) (over_pre hr s))).mp yes
  let g : J ⊕ (Unit ⊕ I) → I ⊕ (J ⊕ Unit) :=
    Sum.elim (fun j => .inr (.inl j)) (Sum.elim (fun u => .inr (.inr u)) Sum.inl)
  have full : Mean P (fun x => Mean Q (F x)) := by
    apply (eventually_congr (hp.1.mono fun x hx =>
      substitute_left low mem hb hq (R := fun y w => R y (Sum.elim w x))
        (over_split (R := R) (over_fix hr g hx)))).mp
    exact main
  let q : J ⊕ (Unit ⊕ I) → Unit ⊕ (I ⊕ J) :=
    Sum.elim (fun j => .inr (.inr j)) (Sum.elim Sum.inl (fun i => .inr (.inl i)))
  have over : BinaryOver D Set.univ F :=
    over_split (R := R) (over_fix (over_top hr) q (a := fun _ => z) (fun _ => trivial))
  have rev := (swap_mean low mem P Q over).mp full
  let d : J ⊕ (Unit ⊕ I) → J ⊕ (I ⊕ (Unit ⊕ J)) :=
    Sum.elim Sum.inl (Sum.elim (fun u => .inr (.inr (.inl u))) (fun i => .inr (.inl i)))
  apply no
  apply Filter.Eventually.mono (hq.1.and rev)
  intro y hy
  exact (substitute_left low mem h hp (R := fun x v => R y (Sum.elim (v ∘ Sum.inl) x))
    (over_split (R := R) (over_fix hr d hy.1))).mpr hy.2

end SparseFO
