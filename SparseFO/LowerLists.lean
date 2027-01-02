module
public import SparseFO.LowerRoles

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable {A : ∀ o, StructureOn L (X o)} (pull : RealPull A D)
include pull

theorem lower_list {k t : ℕ} {l} (b : TagCode D l) (leg : AdmissibleSort A (Describes b))
    (p : Bare (PoolLang L) (Fin k)) (r : Bare (PoolLang L) (Fin k ⊕ Fin k))
    (g : Bare (PoolLang L) (Fin k ⊕ Unit)) (pos : 0 < t) (sz : 2*t ≤ k+1)
    (typed : ∀ o v, Interp (D o) p v → ∀ i, InsideTag (D o) l (v i))
    (recov : ∀ o (s : Finset (Fin k)), s.card = t → ∀ a b, Interp (D o) p a →
      Interp (D o) p b → (∀ i ∈ s, a i = b i) → Interp (D o) r (Sum.elim a b))
    (law : ∀ o, ImageLaw (D o) p r g) :
    ∃ c : TagCode D (ImageTag g), AdmissibleSort A (Describes c) := by
  let c : ∀ _ : Fin k, TagCode D l := fun _ => b
  obtain ⟨d,s,h,e⟩ := lower_domain c pull p typed
  obtain ⟨q,u⟩ := lower_relation c pull r
  refine ⟨JoinedCode c law (lift_typed c h),?_⟩
  have join := join_spec c s h law (EqualBy (SpecOf c) A q)
    (fun _ _ _ _ _ m z _ _ => (u _ _ _ _ _ m z).symm)
  refine (congrArg (AdmissibleSort A) join).mpr (.list (k := k) (t := t) (Describes b) d q leg pos sz (QuotientLaw.mk (u := SpecOf c) (d := d) (r := q) s ?_ ?_) ?_)
  · intro o
    let V := {v // Interp (A o) d v}
    choose v hv tv using fun a : V => (e o a.val).mp a.property
    choose z hz using fun a => (law o).2.1 _ (tv a)
    have t (a b : V) : EqualBy (SpecOf c) A q o a.val b.val ↔ z a = z b :=
      (u _ _ _ _ _ (hv a) (hv b)).trans (((law o).2.2 _ _ _ _ (hz a) (hz b)).symm)
    exact ⟨fun a => (t _ _).mpr rfl,fun f => (t _ _).mpr ((t _ _).mp f).symm,
      fun f l => (t _ _).mpr (((t _ _).mp f).trans ((t _ _).mp l))⟩
  · intro o a y ha hy z
    obtain ⟨v,hv,tv⟩ := (e _ _).mp ha
    obtain ⟨w,hw,_⟩ := (e _ _).mp hy
    cases (picks_eq c hv hw).mp z
    obtain ⟨x,f⟩ := (law o).2.1 v tv
    exact (u _ _ _ _ _ hv hw).mpr (((law o).2.2 _ _ _ _ f f).mp rfl)
  intro o m hm a y ha hy z
  obtain ⟨v,hv,tv⟩ := (e _ _).mp ha
  obtain ⟨w,hw,tw⟩ := (e _ _).mp hy
  exact (u _ _ _ _ _ hv hw).mpr (recov o m hm _ _ tv tw
    fun i hi => (pick_eq c hv hw i).mp (z i hi))

end
end SparseFO
