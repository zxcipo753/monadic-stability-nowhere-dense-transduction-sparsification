module
public import SparseFO.SortRules
public import SparseFO.DefinableCuts

@[expose] public section
open Filter Function Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X I J V W : Type} {D : StructureOn L X} {M : Set X}
    {b : I → X} {a : J → X}

/-- The first block is realized in the base. The second stays fixed. -/
def FinSatOver (D : StructureOn L X) (M : Set X) (b : I → X) (a : J → X) :=
  ∀ R, BinaryOver D M R → R b a → ∃ c, InBase M c ∧ R c a

theorem fs_of_product [Finite I] (h : IndependentOver D M b a) : FinSatOver D M b a := by
  obtain ⟨p,q,hp,hq,t⟩ := h
  intro R hr e
  exact (hp.1.and ((product_inner hp hq hr).mp ((t R hr).mp e))).exists

theorem fs_trace (h : FinSatOver D M b a) :
    ∃ p : Ultrafilter (I → X), Traces D M b p ∧
      ∀ R, BinaryOver D M R → R b a → Mean p (fun u => R u a) := by
  let F := fun R : (I → X) → (J → X) → Prop => {u | InBase M u ∧ R u a}
  let T := {s | ∃ R, BinaryOver D M R ∧ R b a ∧ F R = s}
  have finite (S : Finset (Set (I → X))) (e : ↑S ⊆ T) : (⋂₀ (S : Set (Set (I → X)))).Nonempty := by
    have ex (i : ↥S) := e i.property
    change ∀ i : ↥S, ∃ R, BinaryOver D M R ∧ R b a ∧ F R = i.val at ex
    choose R over yes eq using ex
    obtain ⟨c,inM,g⟩ := h (fun u v => ∀ i, R i u v) (over_all over) yes
    refine ⟨c,Set.mem_sInter.mpr ?_⟩
    intro s hs
    rw [← show F (R ⟨s,hs⟩) = s from eq ⟨s,hs⟩]
    exact ⟨inM,g _⟩
  obtain ⟨p,hp⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty T finite
  have pos (R) (hr : BinaryOver D M R) (e : R b a) : F R ∈ p :=
    hp (show F R ∈ T from ⟨R,hr,e,rfl⟩)
  have base : Mean p (InBase M) := by
    have t : BinaryOver D M (fun (_ : I → X) (_ : J → X) => True) :=
      ⟨Empty,inferInstance,.allOf (I := Empty) Empty.elim,Empty.elim,fun i => i.elim,
        fun _ => iff_of_true (fun i => i.elim) trivial⟩
    exact Eventually.mono (show Mean p (fun u => InBase M u ∧ True) from pos _ t trivial)
      (fun _ g => g.1)
  have hit (R) (hr : BinaryOver D M R) (e : R b a) : Mean p (fun u => R u a) :=
    Eventually.mono (show Mean p (fun u => InBase M u ∧ R u a) from pos _ hr e) (fun _ g => g.2)
  refine ⟨p,⟨base,?_⟩,hit⟩
  intro R hr
  refine ⟨hit (fun u _ => R u) (over_pre hr Sum.inl),?_⟩
  intro e
  by_contra bad
  exact (mean_neg p _).mp (hit (fun u _ => ¬ R u) (over_pre (over_not hr) Sum.inl) bad) e

theorem fs_product [Finite I] [Finite J] (el : ElementaryBase D M) :
    FinSatOver D M b a ↔ IndependentOver D M b a := by
  refine ⟨fun h => ?_,fs_of_product⟩
  obtain ⟨p,hp,g⟩ := fs_trace h
  by_contra bad
  obtain ⟨R,r,t,e⟩ := lacks_trace el hp bad
  exact e (g R r t)

theorem fs_restrict {f : V → I} {g : W → J} (h : FinSatOver D M b a) :
    FinSatOver D M (b ∘ f) (a ∘ g) := by
  intro R r e
  obtain ⟨u,hu,hit⟩ := h (fun x y => R (x ∘ f) (y ∘ g)) (over_pre r (Sum.map f g)) e
  exact ⟨_,fun i => hu (f i),hit⟩

def FlatChart (D : StructureOn L X) (M : Set X) (I : Type) [Finite I] :
    Chart D M (I → X) where
  slot := I
  read := id
  onto := surjective_id
  kernel := by
    apply over_congr (over_all fun i : I =>
      over_equal D M (Sum.inl i : I ⊕ I) (.inr i))
    exact fun _ => ⟨fun e => funext e,fun e i => congrFun e i⟩

theorem fs_images [Finite I] [Finite J] [Finite V] [Finite W]
    (el : ElementaryBase D M) (h : FinSatOver D M b a)
    {f : (I → X) → (V → X)} {g : (J → X) → (W → X)}
    (hf : Spells (FlatChart D M V) f) (hg : Spells (FlatChart D M W) g) :
    FinSatOver D M (f b) (g a) := by
  obtain ⟨p,q,hp,hq,t⟩ := image_independent el hf hg ((fs_product el).mp h)
  intro R r e
  have y := (t _ r).mp e
  obtain ⟨v,⟨c,hc,rfl⟩,k⟩ := (Eventually.and hp.1 y).exists
  exact ⟨c,hc,(hq.2 (R c) (over_fix r id hc)).mpr k⟩

end SparseFO
