module
public import SparseFO.MarkedSwap

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {X I J P : Type} {D : StructureOn L X}
    {E : StructureOn T X} {M : Set X} {x y : X} {G : Set (X × X)}

theorem exchange_color (h : MatchState E M x y G) {a b}
    (m : (a,b) ∈ Exchange D M x y G) (R : X → Prop)
    (fo : Over E M (fun v : Unit → X => R (v ()))) : R a ↔ R b := by
  rcases m with (g|g)|g
  · exact h.2.1 (Point a) (Point b) (fun _ => g.1) _ fo
  · exact (h.2.1 (Point b) (Point a) (fun _ => (rev_test.mp g).1) _ fo).symm
  exact iff_of_eq (congrArg R g.1)

/-- An exchange of two components is elementary in the language with all
new colors. The graph used for the exchange may grow at each quantifier. -/
theorem exchange_truth (d : SwapData D E M x y) (h : MatchState E M x y G)
    (p : RealFO T P I) {a b : I → X} (m : ∀ i, (a i,b i) ∈ Exchange D M x y G) :
    RealSat E p (fun _ => ∅) a ↔ RealSat E p (fun _ => ∅) b := by
  induction p generalizing G with
  | eq i j =>
    exact exchange_type d h (AtTwo (a i) (a j)) (AtTwo (b i) (b j))
      (by rintro (_|_); exact m i; exact m j) _
      (larger_base (plain_eq D (.inl ()) (.inr ())) (Set.empty_subset M))
  | @atom _ _ k r v =>
    rcases d.marks.atom k r with fo|⟨i,R,e⟩
    · exact exchange_type d h (a ∘ v) (b ∘ v) (fun j => m _) _
        (larger_base fo (Set.empty_subset M))
    have unary : Over E M (fun u : Unit → X => R (u ())) :=
      ⟨Empty,inferInstance,.atom r (fun _ => ()),Empty.elim,fun j => j.elim,fun u => e _⟩
    exact (e (a ∘ v)).trans ((exchange_color h (m (v i)) R unary).trans (e (b ∘ v)).symm)
  | mark => simp [RealSat]
  | neg _ ih => exact not_congr (ih h m)
  | conj _ _ ih jh => exact and_congr (ih h m) (jh h m)
  | allOf _ ih => exact forall_congr' fun i => ih i h m
  | subst _ _ _ ih => exact ih h (fun _ => m _)
  | @ex P I J _ p ih =>
    have step {a b : I → X} (g : ∀ i, (a i,b i) ∈ Exchange D M x y G)
        (yes : RealSat E (.ex p) (fun _ => ∅) a) : RealSat E (.ex p) (fun _ => ∅) b := by
      obtain ⟨z,hz⟩ := yes
      obtain ⟨H,sub,t,u,hu⟩ := exchange_tuple d h z
      refine ⟨u,(ih t (a := Sum.elim z a) (b := Sum.elim u b) ?_).mp hz⟩
      rintro (j|i)
      · exact hu j
      exact exchange_grow sub (g i)
    exact ⟨step m,step (fun i => exchange_reverse (m i))⟩

theorem swap_probe (d : SwapData D E M x y)
    (same : ∀ R, Over E M R → (R (Point x) ↔ R (Point y))) (out : x ∉ M) (away : y ∉ M)
    {z : X} (l : ApartAt D M x z) (r : ApartAt D M y z) (p : RealFO T P TwoRoles) :
    AtPair E p x z ↔ AtPair E p y z := by
  let G : Set (X × X) := {(x,y)}
  have h : MatchState E M x y G := ⟨Set.countable_singleton _,map_singleton same,rfl⟩
  apply exchange_truth d h
  rintro (_|_)
  · exact Or.inl (Or.inl ⟨rfl,outside_dependent out,outside_dependent away⟩)
  exact Or.inr ⟨rfl,l,r⟩

theorem lift_apart [Nonempty X] {A : Type} (u : Ultrafilter A) (h : ApartAt D M x y) :
    ApartAt (PowerModel D u) (DiagonalAt u '' M) (DiagonalAt u x) (DiagonalAt u y) := by
  obtain ⟨p,q,hp,hq,t⟩ := h
  exact power_joint u (fun _ => Point x) (fun _ => Point y) hp.1 hq.1
    (fun R hr => (mean_const u _).trans (t R hr))

theorem lift_same [Nonempty X] {A : Type} (u : Ultrafilter A)
    (same : ∀ R, Over D M R → (R (Point x) ↔ R (Point y))) :
    ∀ R, Over (PowerModel D u) (DiagonalAt u '' M) R →
      (R (Point (DiagonalAt u x)) ↔ R (Point (DiagonalAt u y))) := by
  intro R h
  obtain ⟨S,g,e⟩ := power_down u h
  exact ((e (fun _ => Point x)).trans (mean_const _ _)).trans
    ((same _ g).trans ((e (fun _ => Point y)).trans (mean_const _ _)).symm)

end SparseFO
