module
public import SparseFO.RecordPaths

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {U B I X Y : Type} {o : Observation L T U B I}
  {D : StructureOn L Y} {H : Facts U B Empty X} {S Z : Set Y} {A : Prepared L I}
  {V : Ultrafilter ℕ}

theorem on_stream (p : I → Bare L Unit) (A : Prepared L I)
    (yes : ∀ i, Interp A.full (p i) (Point (A.tuple i))) (c : Bool) (n : ℕ) :
    Interp A.full (p (A.role c)) (Point (A.seq (c,n))) := by
  obtain ⟨a,b,h⟩ := A.product
  have first := yes (A.role c)
  rw [← A.start] at first
  exact (stream_in_tag (c := c) h (T := fun x => Interp A.full (p (A.role c)) (Point x))
    (bare_over _ _ _) first).1 n

variable [DecidableEq I] [Finite I]

theorem access_bound (a : Access o D S H) (st : StableTests D) : TableBound (PublicTable o H) := by
  intro i b
  let R := fun (w : Unit → Y) (z : I → Y) => Differs b (OutputTest o D (update z i (w ())))
  let f : I → Unit ⊕ I := fun j => if j = i then .inl () else .inr j
  have fo : BinaryOver D Set.univ R := by
    apply over_congr (over_not (over_iff_const (over_pre (output_over o D _) f) b))
    intro v
    have e : v ∘ f = update (v ∘ Sum.inr) i (v (.inl ())) := by
      funext j; by_cases h : j = i <;> simp [f,h]
    rw [e]
    exact Iff.rfl
  obtain ⟨n,no⟩ := st _ _ R fo
  refine ⟨n,?_⟩
  rintro ⟨u,v,t⟩
  apply no
  refine ⟨fun i => Point (AccessPoint a (u i)),fun j => AccessPoint a ∘ v j,fun j k => ?_⟩
  have g := access_answers a (update (v k) i (u j))
  rw [read_change] at g
  exact (not_congr (iff_congr g.symm Iff.rfl)).trans (t _ _)

theorem placed_frame (a : Access o D S H) (enc : Encodes o D) (law : ComponentTheory D)
    (el : ElementaryBase D Z) (sub : Z ⊆ S)
    {x : I → X} (orig : OnRoles o D (AccessPoint a ∘ x))
    (r : Bool → I) (inj : Injective r) (s : StreamIndex → X)
    (first : ∀ c, s (c,0) = x (r c)) (out : ∀ c, AccessPoint a (s (c,0)) ∉ Z)
    (fixed : ∀ j, j ∉ Set.range r → AccessPoint a (x j) ∈ Z)
    (go : Movable H (AccessBase a Z) s) {p q}
    (h : FullStream D Z (AccessPoint a ∘ s) (PairFilters p q)) :
    Nonempty (Frame (PublicTable o H) (AccessBase a Z) x (Interp D o.relation (AccessPoint a ∘ x))) := by
  have sep := record_regions a ((law .self).2 _ el) enc.sparse h
  have all (i : StreamIndex) : s i ∉ AccessBase a Z := by
    obtain ⟨g,_,fix,send⟩ := go i
    intro hit
    exact out i.1 (g.injective (send.trans (fix _ hit).symm) ▸ hit)
  obtain ⟨W,er,es⟩ := axes_of_stream go all sep r inj first fixed
  have tags (c) (n) : OriginalTag o D (r c) (AccessPoint a (s (c,n))) := by
    have t : OriginalTag o D (r c) (AccessPoint a (s (c,0))) := by
      rw [first]; exact orig _
    exact (stream_in_tag (c := c) h (T := OriginalTag o D (r c)) (bare_over _ _ _) t).1 n
  let d := private_reading a enc el sub
  have ht : FullStream D Z (fun i => d.read ((W.line i.1).pt i.2)) (PairFilters p q) := by
    simp only [es]; exact h
  let u : StreamReading (PublicTable o H) W (Interp D o.relation (AccessPoint a ∘ x))
      L Y o.k o.l :=
    { D := D
      Z := Z
      rel := Interp D o.relation
      table := d
      bound := enc.room
      defn := bare_over _ _ _
      value := Iff.rfl
      unmarked := fun i hit => enc.original _ _ (orig i) ((a.unary _ _).mp hit)
      ordinary := by
        intro c n hit
        rw [er,es] at hit
        exact enc.original _ _ (tags c n) ((a.unary _ _).mp hit)
      base := fun _ h => h
      outside := fun c => by rw [es]; exact out c
      streams := ⟨p,q,ht⟩
      sort := fun c => OriginalTag o D (W.role c)
      definable := fun _ => bare_over _ _ _
      initial := fun c => by rw [er,es]; exact tags c 0
      naming := fun _ => rfl
      low := fun _ => enc.height _ }
  exact ⟨(read_frame u).choose⟩

variable {Z' : Set (PowerSpace V A.space)} {x : I → X}

theorem access_frame [Nonempty A.space] (a : Access o (PowerModel A.full V) Z' H)
    (enc : Encodes o (PowerModel A.full V)) (law : ComponentTheory A.full)
    (orig : OnRoles o A.full A.tuple) (publicSeq : InBase (Public o A.full) A.seq)
    (sub : DiagonalAt V '' A.base ⊆ Z') (inside : InBase Z' (DiagonalAt V ∘ A.seq))
    (point : ∀ i, AccessPoint a (x i) = DiagonalAt V (A.tuple i))
    (maps : ∀ j, Identifies (Big (ExpansionOf o A.full) V) (Big (ExpansionOf o A.full) V) Z' Z'
      (Raised V (Motion (ExpansionOf o A.full) A.base (A.seq (j.1,0)) (A.seq j)))) :
    Nonempty (Frame (PublicTable o H) (AccessBase a (DiagonalAt V '' A.base)) x
      (Interp A.full o.relation A.tuple)) := by
  have pub (j) : DiagonalAt V (A.seq j) ∈ Public o (PowerModel A.full V) :=
    (diag_bare A.full V o.view.dom (Point (A.seq j))).mpr (publicSeq j)
  choose s hs using fun j => read_access a (inside j) (pub j)
  have go : Movable H (AccessBase a (DiagonalAt V '' A.base)) s := by
    refine moves_on_host (F := ExpansionOf o A.full) a.map o.un o.bi a.unary ?_ ?_ hs maps
    · intro t u v
      have eq : Subtype.val ∘ (fun j : Fin 2 => if j = 0 then a.map u else a.map v) =
          fun j => if j = 0 then AccessPoint a u else AccessPoint a v := by
        funext j; by_cases e : j = 0 <;> simp [e,AccessPoint]
      unfold Reduct
      erw [eq]
      exact a.binary _ _ _
    intro z hz
    obtain ⟨w,hw,e⟩ := hz
    have vis : AccessPoint a z ∈ Public o (PowerModel A.full V) := (a.map z).property.2
    rw [← e] at vis
    exact ⟨w,⟨hw,(diag_bare A.full V o.view.dom (Point w)).mp vis⟩,e.symm⟩
  have ty : OnRoles o (PowerModel A.full V) (AccessPoint a ∘ x) := by
    intro i
    rw [comp_apply,point]
    exact (diag_bare A.full V _ (Point _)).mpr (orig _)
  obtain ⟨p,q,t⟩ := A.product
  have ss : AccessPoint a ∘ s = DiagonalAt V ∘ A.seq := funext hs
  have g := placed_frame a enc (enlarge_law law (.step .self V)) (power_base V A.elem)
    sub ty A.role A.inj s (fun c => access_injective a (by rw [hs,point,comp_apply,A.start]))
    (fun c => by rw [hs]; exact diag_out _ (A.outside c))
    (fun i hi => ⟨_,A.fixed i hi,(point i).symm⟩) go
    (p := p.map (DiagonalAt V)) (q := q.map (DiagonalAt V)) (by rw [ss]; exact raise_stream V t)
  have e : AccessPoint a ∘ x = DiagonalAt V ∘ A.tuple := funext point
  rw [e,propext (diag_bare A.full V o.relation A.tuple)] at g
  exact g

end SparseFO
