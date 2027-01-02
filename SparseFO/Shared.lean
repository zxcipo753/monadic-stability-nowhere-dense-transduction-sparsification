module
public import SparseFO.Common

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {A B : Expansion L T} {I : Type}

def Pointing (A B : Expansion L T) (x : I → A.space) (y : I → B.space) :=
  Set.range fun i => (x i,y i)

theorem pointed_match {x : I → A.space} {y : I → B.space}
    (hx : InBase (PublicSet A) x) (hy : InBase (PublicSet B) y)
    (agree : ∀ p : Bare T I, Expressed A p x ↔ Expressed B p y) :
    TraceGraph A B (Pointing A B x y) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    exact ⟨hx i,hy i⟩
  intro J _ p a b h
  choose f eq using h
  have left : x ∘ f = a := funext fun j => congrArg Prod.fst (eq j)
  have right : y ∘ f = b := funext fun j => congrArg Prod.snd (eq j)
  have t := agree (.subst id f p)
  rwa [visible_sub,visible_sub,left,right] at t

def Motion (A : Expansion L T) (M : Set A.space) (x y : A.space) :=
  insert (x,y) ((fun z => (z,z)) '' (M ∩ PublicSet A))

theorem motion_match {M : Set A.space} {x y : A.space}
    (hx : x ∈ PublicSet A) (hy : y ∈ PublicSet A)
    (same : ∀ R, Over A.full M R → (R (Point x) ↔ R (Point y))) :
    TraceGraph A A (Motion A M x y) := by
  constructor
  · rintro _ (rfl|⟨z,t,rfl⟩)
    · exact ⟨hx,hy⟩
    exact ⟨t.2,t.2⟩
  intro J _ p a b h
  let F := {i : J // a i ∈ M ∧ a i = b i}
  let f (i : J) : F ⊕ Unit := if t : a i ∈ M ∧ a i = b i then .inl ⟨i,t⟩ else .inr ()
  let w := fun i : F => a i.val
  have g (i) : (Sum.elim w (Point x) (f i),Sum.elim w (Point y) (f i)) = (a i,b i) := by
    unfold f
    split
    next t => exact Prod.ext rfl t.2
    next t =>
      rcases h i with e|⟨z,u,e⟩
      · exact e.symm
      have l : z = a i := congrArg Prod.fst e
      have r : z = b i := congrArg Prod.snd e
      exact (t ⟨l ▸ u.1,l.symm.trans r⟩).elim
  have l : Sum.elim w (Point x) ∘ f = a := funext fun i => congrArg Prod.fst (g i)
  have r : Sum.elim w (Point y) ∘ f = b := funext fun i => congrArg Prod.snd (g i)
  have hr : Over A.full M (Expressed A p) :=
    ⟨Empty,inferInstance,_,Empty.elim,fun j => j.elim,fun _ => Iff.rfl⟩
  have t := same _ (over_fix hr f (a := w) (fun i => i.property.1))
  rwa [l,r] at t

theorem stream_match {M : Set A.space} {s : StreamIndex → A.space} {p q : Ultrafilter A.space}
    (h : FullStream A.full M s (PairFilters p q)) (vis : InBase (PublicSet A) s)
    (j : StreamIndex) :
    TraceGraph A A (Motion A M (s (j.1,0)) (s j)) := by
  apply motion_match (vis _) (vis _)
  intro R hr
  have one (k : StreamIndex) := h.1.2 1 (fun _ => k)
    (fun _ _ _ => Subsingleton.elim ..) _ (over_pre hr (fun _ => (0 : Fin 1)))
  exact (one (j.1,0)).trans (one j).symm

abbrev Requests := Option (Bool × StreamIndex)
def Source : Requests → Bool
  | none => false
  | some (i,_) => i
def Target : Requests → Bool
  | none => true
  | some (i,_) => i

variable (R : Bool → Expansion L T) (x : ∀ i, I → (R i).space)
  (M : Regions R) (s : ∀ i, StreamIndex → (R i).space)

def InitialMaps : DiagramMaps R Source Target
  | none => Pointing (R false) (R true) (x false) (x true)
  | some (i,j) => Motion (R i) (M i) (s i (j.1,0)) (s i j)

/-- The connecting bijection identifies both visible parts, including
the pointed tuples. Each other bijection is a visible automorphism
on one of those same parts. All fix their specified original bases. -/
theorem common_visible [Finite I] [∀ n, Countable (L n)]
    [∀ i, Nonempty (R i).space] [∀ i, Countable (R i).space]
    (pointed : ∀ i, InBase (PublicSet (R i)) (x i))
    (agree : ∀ p : Bare T I, Expressed (R false) p (x false) ↔ Expressed (R true) p (x true))
    (vis : ∀ i, InBase (PublicSet (R i)) (s i))
    (streams : ∀ i, ∃ p q, FullStream (R i).full (M i) (s i) (PairFilters p q)) :
    ∃ (U : Ultrafilter ℕ) (S : Regions (fun i => Big (R i) U)),
      (∀ i, FullExtension (R i) U (S i)) ∧
      Identifies (Big (R false) U) (Big (R true) U) (S false) (S true)
        (Raised U (Pointing (R false) (R true) (x false) (x true))) ∧
      ∀ i j, Identifies (Big (R i) U) (Big (R i) U) (S i) (S i)
        (Raised U (Motion (R i) (M i) (s i (j.1,0)) (s i j))) := by
  have h : ∀ k, TraceGraph (R (Source k)) (R (Target k)) (InitialMaps R x M s k) := by
    rintro (_|⟨i,j⟩)
    · exact pointed_match (pointed _) (pointed _) agree
    obtain ⟨p,q,h⟩ := streams i
    exact stream_match h (vis i) j
  obtain ⟨U,S,g,all⟩ := common_extensions (R := R) (a := Source) (b := Target)
    (G := InitialMaps R x M s) h
  exact ⟨U,S,g,all none,fun i j => all (some (i,j))⟩


def Reduct (A : Expansion L T) (S : Set A.space) : StructureOn T ↥(VisiblePart A S) :=
  fun n t v => Interp A.full (A.view.rel n t) (Subtype.val ∘ v)

theorem identifies_rel {D E : Expansion L T} {Y : Set D.space} {Z : Set E.space} {G}
    (h : Identifies D E Y Z G) :
    ∃ e : ↥(VisiblePart D Y) ≃ ↥(VisiblePart E Z),
      (∀ z ∈ G, ∃ x, x.val = z.1 ∧ (e x).val = z.2) ∧
      ∀ n t v, Reduct D Y n t v ↔ Reduct E Z n t (e ∘ v) := by
  obtain ⟨e,g,h⟩ := h
  refine ⟨e,g,fun n t v => ?_⟩
  have emp {W : Type} : (Empty.elim : Empty → Finset W) ∘ (Empty.elim : Empty → Empty) =
      Empty.elim := funext fun k => k.elim
  simpa only [Expressed,Interp,Relative,RealSat,Function.comp_id,emp,Reduct,Function.comp_assoc]
    using h _ (.atom t id) v

theorem relative_truth (D : Expansion L T) {P : Type} (p : RealFO T P I)
    (v : I → ↥(VisiblePart D Set.univ)) :
    RealSat D.full (Relative D.view p) (fun _ => ∅) (Subtype.val ∘ v) ↔
    RealSat (Reduct D Set.univ) p (fun _ => ∅) v := by
  induction p with
  | eq i j => simp [Relative,RealSat,Subtype.val_inj]
  | atom r t =>
    have emp : (fun _ : Empty => (∅ : Finset D.space)) = Empty.elim := funext fun k => k.elim
    simp only [Relative,RealSat,Function.comp_def,emp,Reduct,Interp]
  | mark i j => simp [Relative,RealSat]
  | neg p ih => simp only [Relative,RealSat,ih]
  | conj p q h g => simp only [Relative,RealSat,h,g]
  | allOf p h => simp only [Relative,RealSat,fun i => h i v]
  | subst f g p ih =>
    simp only [Relative,RealSat]
    exact ih (v ∘ g)
  | @ex P I J _ p ih =>
    have emp : (fun _ : P => (∅ : Finset D.space)) ∘ (Empty.elim : Empty → P) =
        Empty.elim := funext fun k => k.elim
    have e (w : J → ↥(VisiblePart D Set.univ)) :
        Subtype.val ∘ Sum.elim w v = Sum.elim (Subtype.val ∘ w) (Subtype.val ∘ v) := by
      funext i; cases i <;> rfl
    simp only [Relative,RealSat,emp]
    constructor
    · rintro ⟨a,ha,t⟩
      let w : J → ↥(VisiblePart D Set.univ) := fun j => ⟨a j,trivial,ha j⟩
      refine ⟨w,(ih _).mp ?_⟩
      rw [e]
      exact t
    rintro ⟨w,t⟩
    have u := (ih _).mpr t
    rw [e] at u
    exact ⟨_,fun j => (w j).property.2,u⟩

theorem visible_truth (D : Expansion L T) (p : Bare T I)
    (v : I → ↥(VisiblePart D Set.univ)) :
    Expressed D p (Subtype.val ∘ v) ↔ Interp (Reduct D Set.univ) p v := by
  have emp {W : Type} : (fun _ : Empty => (∅ : Finset W)) = Empty.elim := funext fun k => k.elim
  simpa only [Expressed,Interp,emp] using relative_truth D p v


end SparseFO
