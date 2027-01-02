module
public import SparseFO.LiftKernels

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable [∀ k, Countable (L k)] (A : ∀ o, StructureOn L (X o)) (j : ℕ → PoolJob)
    (fair : FairPool j)
include fair

theorem carry_list {k t : ℕ} {l} (b : TagCode (WholePool A j) l)
    (leg : PoolTags (WholePool A j) l)
    {d : Bare L (Places (fun _ : Fin k => Describes b))}
    {r : Bare L (Places (fun _ : Fin k => Describes b) ⊕ Places (fun _ : Fin k => Describes b))}
    (pos : 0 < t) (sz : 2*t ≤ k+1) (s : QuotientLaw (fun _ : Fin k => Describes b) A d r)
    (recov : ∀ o (s : Finset (Fin k)), s.card = t → ∀ a b', Interp (A o) d a → Interp (A o) d b' →
      (∀ i ∈ s, (Describes b).same o (PickAt (fun _ => Describes b) a i)
        (PickAt (fun _ => Describes b) b' i)) → Interp (A o) r (Sum.elim a b')) :
    Carried (WholePool A j)
      (BuiltSort (fun _ : Fin k => Describes b) A d (EqualBy (fun _ => Describes b) A r)) := by
  let D := WholePool A j
  let c : ∀ _ : Fin k, TagCode D l := fun _ => b
  obtain ⟨p,h⟩ := read_up A j c d
  obtain ⟨q,eq,cor⟩ := pool_kernel A j c s
  have typed := lift_typed c (A := A) (d := d) (p := p) h
  have recovers (o) (u : Finset (Fin k)) (e : u.card = t) (v w) (a : Interp (D o) p v)
      (z : Interp (D o) p w) (m : ∀ i ∈ u, v i = w i) : Interp (D o) q (Sum.elim v w) := by
    obtain ⟨x,f,hx⟩ := (h o v).mp a
    obtain ⟨y,g,hy⟩ := (h o w).mp z
    exact (cor o x y v w f g hx hy).mpr (recov _ u e _ _ hx hy
      fun i b => (pick_eq c f g i).mpr (m i b))
  obtain ⟨e,m,u⟩ := leg
  have ok : ∀ᶠ n in atTop, ListReady D n t p q := by
    filter_upwards [eventually_ge_atTop m] with n le
    exact ⟨pos,sz,fun o v a i => (u o _ (typed o v a i)).trans le,eq,recovers⟩
  obtain ⟨n,_,w,_⟩ := whole_list A j m fair p q ok
  let g := PoolGraph L n (Fin k)
  have law (o) : ImageLaw (D o) p q g :=
    ⟨fun a x z => ((w o).1 a x z).1,(w o).2.1,(w o).2.2⟩
  refine ⟨ImageTag g,⟨.lists l p q g e pos sz ?_ ?_ ?_,n+1,?_⟩,_,
    join_spec c s.toSaturatedRoles h law (EqualBy _ A r) cor⟩
  · rintro _ _ ⟨o,a⟩; cases a; exact typed o
  · rintro _ _ ⟨o,a⟩; cases a; exact recovers o
  · rintro _ _ ⟨o,a⟩; cases a; exact law o
  rintro o x ⟨v,t⟩
  exact ((w o).1 v x t).2.le

end
end SparseFO
