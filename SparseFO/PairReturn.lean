module
public import SparseFO.RowReturn

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} {A : Bare L Unit → Prop} {X I J : Type}
  {D : StructureOn L X} {R T : Signal L I}
variable [Fintype I] [DecidableEq I] {k l : ℕ} {u q : I → Bare L Unit} {r : Bare L I}
  {g : I → Bare L (Fin k ⊕ Unit)} {d : I → ℕ}

variable (e : ExceptionCode K I) (p b : Bare L TwoRoles)

def PairGuard (u : I → Bare L Unit) : Bare L TwoRoles :=
  .conj (.subst id (fun _ => .inl ()) (u e.val.1))
    (.conj (.subst id (fun _ => .inr ()) (u e.val.2.1)) (FinTest e.val.2.2))

omit [Fintype I] [DecidableEq I] in
theorem pair_guard (D : StructureOn L X) (u : I → Bare L Unit) (x y : X) :
    Interp D (PairGuard e u) (AtTwo x y) ↔
      InsideTag D (u e.val.1) x ∧ InsideTag D (u e.val.2.1) y ∧ AtPair D (FinTest e.val.2.2) x y := by
  have emp : (fun _ => ∅ : Empty → Finset X) = Empty.elim := funext fun i => i.elim
  unfold AtPair
  rw [emp]
  exact Iff.rfl

omit [Fintype I] [DecidableEq I] in
theorem guarded_small (u : I → Bare L Unit) : SmallLink K (PairGuard e u) := by
  obtain ⟨n,_,h⟩ := e.property.2
  refine ⟨n,?_⟩
  rintro X D m ⟨x,y,f,g,t⟩
  exact h _ _ m ⟨x,y,f,g,fun i j => ((pair_guard e _ _ _ _).mp (t i j)).2.2⟩

def PairAttach (D : StructureOn L X) (z : X) (x : I → X) :=
  Interp D p (AtTwo z (x e.val.1)) ∧ Interp D b (AtTwo z (x e.val.2.1))

def JoinedCall (r : Bare L I) : Bare L (MergedRoles e) :=
  let z : I ⊕ MergedRoles e := .inr (.inl ())
  .ex (I := I) (.conj (.subst id Sum.inl r)
    (.conj (.conj (.subst id (AtTwo z (.inl e.val.1)) p)
      (.subst id (AtTwo z (.inl e.val.2.1)) b))
      (.allOf fun j : ↥(OtherRoles e) => .eq (.inl j.val) (.inr (.inr j)))))

theorem joined_call (r : Bare L I) (D : StructureOn L X) (v : MergedRoles e → X) :
    Interp D (JoinedCall e p b r) v ↔ ∃ x, Interp D r x ∧ PairAttach e p b D (v (.inl ())) x ∧
      ∀ j : ↥(OtherRoles e), x j = v (.inr j) := by
  have h (x : I → X) (i : I) :
      Sum.elim x v ∘ AtTwo (.inr (.inl ())) (.inl i) = AtTwo (v (.inl ())) (x i) := by
    funext z; cases z <;> rfl
  simp only [JoinedCall,Interp,RealSat,h,PairAttach,comp_def,Sum.elim_inl,Sum.elim_inr]
  rfl

theorem joined_typed {a : Bare L Unit} (names : PairImage D p b a (PairGuard e u))
    (typed : GuardedOn D u r) :
    GuardedOn D (Sum.elim (fun _ => a) (fun j : ↥(OtherRoles e) => u j))
      (JoinedCall e p b r) := by
  intro v hit j
  obtain ⟨x,h,⟨l,t⟩,eq⟩ := (joined_call _ _ _ _ _ _).mp hit
  cases j with
  | inl w => exact (names.typed _ _ _ l t).1
  | inr w =>
    rw [← eq]
    exact typed x h w

def FixPair (v : Unit ⊕ I → X) : MergedRoles e → X :=
  v ∘ Sum.map id Subtype.val

theorem joined_exact {a : Bare L Unit} (names : PairImage D p b a (PairGuard e u))
    (r : Bare L I) (x : I → X) (z : Unit → X) (m : PairAttach e p b D (z ()) x) :
    Interp D (JoinedCall e p b r) (FixPair e (Sum.elim z x)) ↔ Interp D r x := by
  rw [joined_call]
  refine ⟨?_,fun h => ⟨x,h,m,fun _ => rfl⟩⟩
  rintro ⟨v,t,⟨l,h⟩,g⟩
  have eq : v = x := by
    funext j
    by_cases f : j = e.val.1
    · subst j; exact names.left _ _ _ l m.1
    by_cases w : j = e.val.2.1
    · subst j; exact names.right _ _ _ h m.2
    exact g ⟨j,mem_erase.mpr ⟨w,mem_erase.mpr ⟨f,mem_univ _⟩⟩⟩
  rwa [← eq]

theorem read_restriction (prev : Shorter K A (Fintype.card I)) (form : SortFormation K A)
    (tags : ∀ i, A (u i)) (typed : ∀ X D, K X D → GuardedOn D u r) :
    Readable K A (fun _ D v => Exceptional D v e ∧ Interp D r v) := by
  obtain ⟨a,left,right,tag,names⟩ := form.pair _ _ _ (tags e.val.1) (tags e.val.2.1)
    (guarded_small e u) (fun _ _ _ x y h =>
      ⟨((pair_guard _ _ _ x y).mp h).1,((pair_guard _ _ _ x y).mp h).2.1⟩)
  have small : Fintype.card (MergedRoles e) < Fintype.card I := by
    rw [Fintype.card_sum,Fintype.card_unit,Fintype.card_coe]
    have := pair_arity e
    omega
  have inner := prev (MergedRoles e) ⟨.inl ()⟩ small _ (JoinedCall e left right r)
    (by rintro (_|j); exact tag; exact tags _) (fun X D m =>
      joined_typed e left right (names X D m) (typed X D m))
  have hl : SmallLink K left := link_of_function fun X D m => (names X D m).left
  have hr : SmallLink K right := link_of_function fun X D m => (names X D m).right
  have ports : Readable K A (fun _ D (v : Unit ⊕ I → _) =>
      PairAttach e left right D (v (.inl ())) (v ∘ Sum.inr)) :=
    read_and (read_link (I := Unit ⊕ I) hl (.inl ()) (.inr e.val.1))
      (read_link (I := Unit ⊕ I) hr (.inl ()) (.inr e.val.2.1))
  have joint := read_and ports (read_pre inner (Sum.map id Subtype.val))
  apply read_congr (read_bounded joint (u := fun _ => a) (fun _ => tag) ?_)
  · intro X D m x
    constructor
    · rintro ⟨z,h,f⟩
      have hit := (names X D m).typed _ _ _ h.1 h.2
      exact ⟨((pair_guard _ _ _ _ _).mp hit.2).2.2,
        (joined_exact e _ _ (names X D m) r x z h).mp f⟩
    rintro ⟨t,h⟩
    have g := typed X D m x h
    obtain ⟨z,hz,_⟩ := (names X D m).total (x e.val.1) (x e.val.2.1)
      ((pair_guard _ _ _ _ _).mpr ⟨g _,g _,t⟩)
    exact ⟨Point z,hz,(joined_exact e _ _ (names X D m) r x (Point z) hz).mpr h⟩
  intro X D m v _ h j
  exact ((names X D m).typed _ _ _ h.1.1 h.1.2).1

omit [Fintype I] [DecidableEq I] in
theorem read_exception : Readable K A (fun _ D v => Exceptional D v e) := by
  have eq (X) (D : StructureOn L X) (x y) :
      Interp D (FinTest e.val.2.2) (AtTwo x y) ↔ AtPair D (FinTest e.val.2.2) x y := by
    unfold AtPair
    rw [show (fun _ => ∅ : Empty → Finset X) = Empty.elim from funext fun i => i.elim]
    exact Iff.rfl
  obtain ⟨n,_,t⟩ := e.property.2
  have small : SmallLink K (FinTest e.val.2.2) := by
    refine ⟨n,?_⟩
    rintro X D m ⟨a,c,ia,ic,h⟩
    exact t X D m ⟨a,c,ia,ic,fun i j => (eq _ _ _ _).mp (h i j)⟩
  exact read_congr (read_link small e.val.1 e.val.2.1) (fun _ _ _ _ => eq _ _ _ _)

end
end SparseFO
