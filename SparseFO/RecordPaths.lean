module
public import SparseFO.Access

@[expose] public section
open Function Filter
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {U B I X Y : Type} {o : Observation L T U B I}
  {D : StructureOn L Y} {H : Facts U B Empty X} {S Z : Set Y} {x y : Y} {r : ℕ}

theorem linked_records (law : Splits D Z) (small : NoBicliques (Records o D))
    (hx : x ∉ Z) (hy : y ∉ Z) (edge : VisibleEdge (Records o D) x y) : ¬ ApartAt D Z x y := by
  obtain ⟨_,b,g⟩ := edge
  obtain ⟨n,ban⟩ := small b
  intro ind
  have go {v w : Y} (hv : v ∉ Z) (hw : w ∉ Z) (sep : ApartAt D Z v w)
      (hit : (Records o D).binary b v w) : False := by
    obtain ⟨p,q,hp,hq,t⟩ := sep
    exact ban (product_rectangle (P := p) (Q := q) (fun a => a ()) (fun a => a ()) _
      (point_diffuse hv hp) (point_diffuse hw hq) ((t _ (record_formula o D b Z)).mp hit) n)
  exact g.elim (go hx hy ind) (go hy hx (law.sym ind))

theorem record_path (law : Splits D Z) (small : NoBicliques (Records o D))
    (path : Within (VisibleEdge (Records o D)) (· ∉ Z) x r y) : ¬ ApartAt D Z x y := by
  induction r generalizing y with
  | zero => rw [← path.2]; exact outside_dependent path.1
  | succ r ih =>
    rcases path with h|⟨hy,z,t,e⟩
    · exact ih h
    intro ind
    exact linked_records law small (within_end (P := (· ∉ Z)) t) hy e
      (law.sym ((law.split ind z).resolve_left (ih t)))

theorem access_edge (a : Access o D S H) (x y) (h : VisibleEdge H x y) :
    VisibleEdge (Records o D) (AccessPoint a x) (AccessPoint a y) := by
  obtain ⟨ne,b,e⟩ := h
  exact ⟨(access_injective a).ne ne,b,e.imp (a.binary _ _ _).mp (a.binary _ _ _).mp⟩

theorem record_regions (a : Access o D S H) (law : Splits D Z)
    (small : NoBicliques (Records o D)) {v : StreamIndex → X}
    {P : StreamIndex → Ultrafilter Y} (stream : FullStream D Z (AccessPoint a ∘ v) P) :
    DistinctRegions H (AccessBase a Z) v := by
  intro i j z h g
  by_contra ne
  obtain ⟨n,path⟩ := component_common h g
  apply record_path law small (mapped_region (AccessPoint a) (access_edge a)
    (fun _ h => h) path)
  let p (i) := (P i).map Point
  have tr (i) : Traces D Z (Point (AccessPoint a (v i))) (p i) := by
    refine ⟨?_,?_⟩
    · simp only [p,Ultrafilter.coe_map,eventually_map]
      exact Eventually.mono (stream.1.1 i) fun _ h _ => h
    intro R hr
    exact axis_type stream i.1 i.2 (T := fun x => R (Point x)) hr
  refine ⟨_,_,tr i,tr j,fun R hr => ?_⟩
  let F (u w : Fin 1 → Y) := R (Point (u 0)) (Point (w 0))
  have hf : BinaryOver D Z F :=
    over_slice (A := Fin 1 ⊕ Fin 1) hr (fun _ => .inl 0) (fun _ => .inr 0)
  exact stream.2 1 1 (fun _ => i) (fun _ => j) (fun _ _ _ => Subsingleton.elim ..)
    (fun _ _ _ => Subsingleton.elim ..) (fun _ _ => ne) F hf

variable {V : Ultrafilter TrialPlace} [Nonempty Y] [Finite B]

theorem lifted_edge {u v : TrialPlace → Y}
    (hit : Mean V (fun w => VisibleEdge (Records o D) (u w) (v w))) :
    VisibleEdge (Records o (PowerModel D V)) (LiftPoint V u) (LiftPoint V v) := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨_,g,e⟩ := (Eventually.and hit ((lift_equal _ _ _).mp h)).exists
    exact g.1 e
  let t (b : B) (w) := (Records o D).binary b (u w) (v w) ∨ (Records o D).binary b (v w) (u w)
  obtain ⟨b,h⟩ := (finite_mean_exists V t).mpr (Eventually.mono hit fun _ h => h.2)
  have pass (x y : TrialPlace → Y) :
      Mean V (fun w => (Records o D).binary b (x w) (y w)) →
      (Records o (PowerModel D V)).binary b (LiftPoint V x) (LiftPoint V y) := by
    let z := fun w (j : Fin 2) => if j = 0 then x w else y w
    have eq : LiftBlock V z = fun j => if j = 0 then LiftPoint V x else LiftPoint V y := by
      funext j
      by_cases g : j = 0 <;> simp [LiftBlock,z,g]
    have e := power_truth (D := D) V (o.view.rel _ (o.bi b)) Empty.elim
      (fun _ => Empty.elim) (fun k => k.elim) z
    rw [eq] at e
    exact e.mpr
  refine ⟨b,?_⟩
  by_cases left : Mean V (fun w => (Records o D).binary b (u w) (v w))
  · exact Or.inl (pass _ _ left)
  exact Or.inr (pass _ _ (Eventually.mono (Eventually.and h ((mean_neg _ _).mpr left))
    fun _ g => g.1.resolve_left g.2))

abbrev BranchTable (X : Type) := ∀ s : TrialStage, Fin s.2 → X → Prop
def BranchPart (P : BranchTable X) (c : Bool) (w : TrialPlace) := P w.stage (LateIndex w c)

omit [Nonempty Y] [Finite B] in
theorem late_out (law : IndexLaw V) {P : BranchTable X}
    (dis : ∀ s i j x, P s i x → P s j x → i = j)
    {f : X → Y} (inj : Injective f) {u : TrialPlace → X} {c : Bool}
    (inside : Mean V (fun w => BranchPart P c w (u w))) :
    LiftPoint V (f ∘ u) ∉ Past (ConstantFamily Y) V := by
  rintro ⟨n,g,e⟩
  let T := fun (s : TrialStage) (v : Fin n → Fin s.2) (i _ : Fin s.2) =>
    ∃ x, P s i x ∧ g s v = f x
  let k := if c then 1 else 0
  have hit : Mean V (fun w => T w.stage (History n w) (w.pos (Late k)) (w.pos (Late (k+1)))) :=
    Eventually.mono (Eventually.and inside ((lift_equal _ _ _).mp e)) fun w h => ⟨u w,h⟩
  have step : Early n < Early (n+1) := Sum.Lex.inl_lt_inl_iff.mpr (Nat.lt_succ_self _)
  have early := (shift_pair law (n := n) (fun j _ => Sum.Lex.inl_lt_inr j k)
    (show Late k < Late (k+1) from Sum.Lex.inr_lt_inr_iff.mpr (Nat.lt_succ_self _))
    (fun _ lt => Sum.Lex.inl_lt_inl_iff.mpr lt) step T).mp hit
  obtain ⟨w,⟨x,hx,l⟩,⟨y,hy,t⟩,lt⟩ := (Eventually.and early (Eventually.and hit
    (ordered_indices law (show Early n < Late k from Sum.Lex.inl_lt_inr _ _)))).exists
  exact lt.ne (dis _ _ _ _ hx ((inj (l.symm.trans t)).symm ▸ hy))

theorem walk_in_power (law : IndexLaw V) (a : Access o D S H) {P : BranchTable X}
    (dis : ∀ s i j x, P s i x → P s j x → i = j) {u v : TrialPlace → X} {c : Bool}
    (path : Mean V (fun w => Within (VisibleEdge H) (BranchPart P c w) (u w) r (v w))) :
    Within (VisibleEdge (Records o (PowerModel D V))) (· ∉ Past (ConstantFamily Y) V)
      (LiftPoint V (AccessPoint a ∘ u)) r (LiftPoint V (AccessPoint a ∘ v)) := by
  induction r generalizing v with
  | zero =>
    exact ⟨late_out law dis (access_injective a) (u := u) (c := c)
      (Eventually.mono path fun _ h => h.1),(lift_equal _ _ _).mpr
        (Eventually.mono path fun _ h => congrArg _ h.2)⟩
  | succ r ih =>
    by_cases short : Mean V (fun w => Within (VisibleEdge H) (BranchPart P c w) (u w) r (v w))
    · exact Or.inl (ih short)
    let step := fun w t => Within (VisibleEdge H) (BranchPart P c w) (u w) r t ∧ VisibleEdge H t (v w)
    have ex (w) : ∃ t, (∃ z, step w z) → step w t := by
      by_cases h : ∃ z, step w z
      · exact ⟨_,fun _ => h.choose_spec⟩
      exact ⟨v w,fun e => (h e).elim⟩
    choose t ht using ex
    have large := Eventually.and path ((mean_neg _ _).mpr short)
    have yes : Mean V (fun w => step w (t w)) :=
      Eventually.mono large fun w h => ht w (h.1.resolve_left h.2).2
    exact Or.inr ⟨late_out law dis (access_injective a) (u := v) (c := c)
      (Eventually.mono path fun _ => within_end),_,ih (Eventually.mono yes fun _ h => h.1),
      lifted_edge (Eventually.mono yes fun _ h => access_edge a _ _ h.2)⟩

theorem records_sparse (a : Access o D S H) (law : ComponentTheory D)
    (sparse : ∀ v : Ultrafilter TrialPlace, NoBicliques (Records o (PowerModel D v))) :
    SparseHost H := by
  intro r
  by_contra! bad
  have each (s : TrialStage) := bad s.2
  unfold CliqueMinor at each
  choose P u cen dis walk contact using each
  obtain ⟨V,h⟩ := index_limit Unit Blocks
  let A := AccessPoint a
  let W := ConstantFamily Y
  let _ : ∀ s, Nonempty (W s) := fun _ => inferInstanceAs (Nonempty Y)
  let t (c : Bool) (w : TrialPlace) := u w.stage (LateIndex w c)
  let C : RowTable W Unit := fun s i => Point (A (u s i))
  have el : ElementaryBase (PowerModel D V) (Past W V) :=
    past_elementary (W := W) (fun _ => D) V
  have sep : ApartAt (PowerModel D V) (Past W V)
      (LiftPoint V (A ∘ t false)) (LiftPoint V (A ∘ t true)) :=
    late_independent h (fun _ => D) C C
  have ex (w : TrialPlace) : ∃ x y, LateIndex w false ≠ LateIndex w true →
      BranchPart P false w x ∧ BranchPart P true w y ∧ VisibleEdge H x y := by
    by_cases e : LateIndex w false ≠ LateIndex w true
    · obtain ⟨x,y,g⟩ := contact w.stage _ _ e
      exact ⟨x,y,fun _ => g⟩
    exact ⟨t false w,t true w,fun ne => (e ne).elim⟩
  choose l m g using ex
  have ne : Mean V (fun w => LateIndex w false ≠ LateIndex w true) :=
    Eventually.mono (ordered_indices h
      (show Late 0 < Late 1 from Sum.Lex.inr_lt_inr_iff.mpr (Nat.zero_lt_succ 0))) fun _ e => e.ne
  have ev := Eventually.mono ne g
  have p := walk_in_power h a dis (u := t false) (v := l) (c := false) (r := r)
    (Eventually.mono ev fun _ e => walk _ _ _ e.1)
  have q := walk_in_power h a dis (u := t true) (v := m) (c := true) (r := r)
    (Eventually.mono ev fun _ e => walk _ _ _ e.2.1)
  have edge : VisibleEdge (Records o (PowerModel D V)) (LiftPoint V (A ∘ l)) (LiftPoint V (A ∘ m)) :=
    lifted_edge (Eventually.mono ev fun _ e => access_edge a _ _ e.2.2)
  have path := join_inside (s := r) (r := r+1)
    (Or.inr ⟨within_end q,_,p,edge⟩) (turn_inside q)
  exact record_path ((law (.step .self V)).2 _ el) (sparse V) path sep

end SparseFO
