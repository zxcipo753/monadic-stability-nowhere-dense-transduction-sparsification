module
public import SparseFO.Readings

@[expose] public section
open Function
open scoped Classical
namespace SparseFO

variable {U B N X Y I : Type} {H : Facts U B N X} {M : Set X} [DecidableEq I]
  {F : VisibleTable H I} {x : I → X} {i j : I} {k l : ℕ} {b : Prop}
  {R : Matrix (fun _ : I => Y)} {d : Reading F M R k l}

/-- The geometric data for the two axes, before any profiles are chosen. -/
structure Axes (H : Facts U B N X) (M : Set X) (x : I → X) where
  role : Bool → I
  inj : Injective role
  line : Bool → Copies H M
  start : ∀ c, (line c).pt 0 = x (role c)
  apart : ∀ c e, c ≠ e → ∀ m n, (line c).part m ≠ (line e).part n
  fixed : ∀ i, i ∉ Set.range role → x i ∈ M

omit [DecidableEq I] in
theorem axes_of_stream {v : StreamIndex → X} (go : Movable H M v)
    (out : ∀ i, v i ∉ M) (sep : DistinctRegions H M v)
    (r : Bool → I) (inj : Injective r) (start : ∀ c, v (c,0) = x (r c))
    (fixed : ∀ i, i ∉ Set.range r → x i ∈ M) :
    ∃ A : Axes H M x, A.role = r ∧ ∀ c n, (A.line c).pt n = v (c,n) := by
  let C := Designated go out sep
  have apart (c e : Bool) (ne : c ≠ e) (m n : ℕ) : (C c).part m ≠ (C e).part n := by
    intro h
    have t : (C c).pt m ∈ (C e).part n := h ▸ (C c).inside m
    exact ne (congrArg Prod.fst (sep (c,m) (e,n) _ ((C c).inside m) t))
  exact ⟨⟨r,inj,C,start,apart,fixed⟩,rfl,fun _ _ => rfl⟩

/-- Coordinates and profiles on one side of a comparison. -/
structure Frame (F : VisibleTable H I) (M : Set X) (x : I → X) (b : Prop)
    extends Axes H M x where
  prof : Bool → X
  home : ∀ c, prof c ∈ M
  mark : ∀ c, Marked F (role c) (prof c)
  follows : ∀ c, Tracks F (role c) (line c) (prof c)
  single : ∀ c, F.bit (update x (role c) (prof c)) ↔ b
  pair : ∀ c e, c ≠ e →
    (F.bit (update (update x (role c) (prof c)) (role e) (prof e)) ↔ b)

theorem single_reading {a : Presentation R i k l} {p : X}
    (code : d.presents i a p) (orig : ∀ j, ¬ Marked F j (x j)) :
    F.bit (update x i p) ↔ Promote R i a.val (d.read ∘ x) := by
  let u : Lists (fun _ : I => Y) k := fun _ => a.val
  refine (d.evaluates _ [i] (by simp) (by simp) ?_ u ?_).trans ?_
  · intro j
    by_cases e : j = i
    · simp [e,d.tagged _ _ _ code]
    simp [e,orig]
  · intro j h
    have e := List.mem_singleton.mp h
    subst j
    exact ⟨a,by simpa using code,rfl⟩
  exact iff_of_eq (eval_restrict R [i] (q := u) (fun _ _ => rfl) (y := d.read ∘ x)
    (fun j h => by simp at h; simp [h]))

variable [Finite I] {A : Axes H M x}

/-- The private interpretation of the shared graph on one side.
The class bound is used only for the two original role tests. -/
structure StreamReading (F : VisibleTable H I) (A : Axes H M x) (b : Prop)
    (L : ℕ → Type) (Y : Type) (k l : ℕ) where
  D : StructureOn L Y
  Z : Set Y
  rel : Matrix (fun _ : I => Y)
  table : Reading F M rel k l
  bound : 2*(l^2+l) < k
  defn : Over D Z rel
  value : rel (table.read ∘ x) ↔ b
  unmarked : ∀ i, ¬ Marked F i (x i)
  ordinary : ∀ c n, ¬ Marked F (A.role c) ((A.line c).pt n)
  base : ∀ z ∈ M, table.read z ∈ Z
  outside : ∀ c, table.read ((A.line c).pt 0) ∉ Z
  streams : ∃ p q, FullStream D Z (fun i => table.read ((A.line i.1).pt i.2)) (PairFilters p q)
  sort : Bool → Y → Prop
  definable : ∀ c, Over D Z (fun v : Unit → Y => sort c (v ()))
  initial : ∀ c, sort c (table.read ((A.line c).pt 0))
  naming : ∀ c, table.named (A.role c) = {y | y ∈ Z ∧ sort c y}
  low : ∀ c, ¬ Ladder (fun w u => rel (update u (A.role c) w)) (l+1)

variable {L : ℕ → Type} (s : StreamReading F A b L Y k l)

theorem axis_rectangle (c e : Bool) (ne : c ≠ e) (m n : ℕ) :
    PairEval s.rel (s.table.read ∘ x) (A.role c) (A.role e)
      (s.table.read ((A.line c).pt m)) (s.table.read ((A.line e).pt n)) ↔ b := by
  obtain ⟨p,q,h⟩ := s.streams
  have rest (j) (u : j ≠ A.role false) (v : j ≠ A.role true) :
      (s.table.read ∘ x) j ∈ s.Z := by
    refine s.base _ (A.fixed _ ?_)
    rintro ⟨_|_,t⟩
    · exact u t.symm
    exact v t.symm
  have diff := A.inj.ne Bool.false_ne_true
  have board := (product_board s.defn diff _ rest h (k := 1) (by decide)).1
  have first (u v : ℕ) :
      PairEval s.rel (s.table.read ∘ x) (A.role false) (A.role true)
        (s.table.read ((A.line false).pt u)) (s.table.read ((A.line true).pt v)) ↔ b := by
    refine (iff_of_eq (board u v)).trans ?_
    have g (c) : s.table.read ((A.line c).pt 0) = (s.table.read ∘ x) (A.role c) :=
      congrArg _ (A.start c)
    change s.rel (update (update (s.table.read ∘ x) _ (s.table.read ((A.line false).pt 0)))
      _ (s.table.read ((A.line true).pt 0))) ↔ b
    rw [g,g,update_eq_self,update_eq_self]
    exact s.value
  cases c <;> cases e
  · exact (ne rfl).elim
  · exact first m n
  · unfold PairEval
    rw [update_comm diff.symm]
    exact first n m
  exact (ne rfl).elim

include s in
theorem choose_profile (c : Bool) :
    ∃ z ∈ M, Marked F (A.role c) z ∧ Tracks F (A.role c) (A.line c) z ∧
      ∀ e, c ≠ e → ∀ n, F.bit (update (update x (A.role e) ((A.line e).pt n)) (A.role c) z) ↔ b := by
  obtain ⟨p,q,h⟩ := s.streams
  obtain ⟨_,a,ha,good,_⟩ := tagged_presentation (c := c) h (s.outside c) (s.definable c)
    (s.initial c) s.defn (A.role c) (s.low c) s.bound
  obtain ⟨z,hz,t⟩ := s.table.base _ a (by rw [s.naming]; exact ha)
  refine ⟨z,hz,s.table.tagged _ _ _ t,profile_tracks s.bound a t (s.ordinary c)
    (fun f hf => (good f hf).2),?_⟩
  intro e ne n
  have orig (j) : ¬ Marked F j (update x (A.role e) ((A.line e).pt n) j) := by
    by_cases g : j = A.role e
    · subst j
      simpa using s.ordinary e n
    simpa [g] using s.unmarked j
  refine (single_reading t orig).trans ?_
  rw [read_change,← (good Fin.val Fin.val_injective).2.2]
  exact iff_of_eq (vote_constant (show 0 < k by have := s.bound; omega)
    (fun i => propext (axis_rectangle s e c ne.symm n i.val)))

include s in
theorem read_frame : ∃ f : Frame F M x b, f.toAxes = A := by
  choose z home mark tracks all using choose_profile s
  have one (c : Bool) : F.bit (update x (A.role c) (z c)) ↔ b := by
    have t := all c (!c) (by cases c <;> decide) 0
    rwa [A.start,update_eq_self] at t
  have two (c e) (ne : c ≠ e) :
      F.bit (update (update x (A.role c) (z c)) (A.role e) (z e)) ↔ b := by
    have diff := A.inj.ne ne
    have m : OtherMark F (A.role e) (update x (A.role c) (z c)) :=
      ⟨_,diff,by simpa using mark c⟩
    obtain ⟨n,h⟩ := tracks e _ m
    have g := h n le_rfl
    dsimp only at g
    rw [update_comm diff] at g
    exact g.symm.trans (all c e ne n)
  exact ⟨⟨A,z,home,mark,tracks,one,two⟩,rfl⟩

end SparseFO
