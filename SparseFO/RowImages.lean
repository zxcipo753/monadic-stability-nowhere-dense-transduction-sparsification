module
public import SparseFO.CallRanks
import all SparseFO.Role

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} {A : Bare L Unit → Prop} {X I J : Type}
  {D : StructureOn L X} {R T : Signal L I}
variable [Fintype I] [DecidableEq I] {k l : ℕ} {u q : I → Bare L Unit} {r : Bare L I}
  {g : I → Bare L (Fin k ⊕ Unit)} {d : I → ℕ}

def RowNames (D : StructureOn L X) (u q : I → Bare L Unit) (r : Bare L I)
    (b : I → Bare L TwoRoles) :=
  ∀ i, (∀ x y, Interp D (b i) (AtTwo x y) → InsideTag D (u i) x ∧ InsideTag D (q i) y) ∧
    (∀ x, InsideTag D (u i) x → ∃ y, Interp D (b i) (AtTwo x y)) ∧
    (∀ y, InsideTag D (q i) y → ∃ x, Interp D (b i) (AtTwo x y)) ∧
    ∀ x y a c, Interp D (b i) (AtTwo x a) → Interp D (b i) (AtTwo y c) →
      (a = c ↔ ObjectRow (FlatMatrix D r) i x = ObjectRow (FlatMatrix D r) i y)

theorem form_rows (h : SortFormation K A) (tags : ∀ i, A (u i)) (r : Bare L I) :
    ∃ q b, (∀ i, A (q i)) ∧ ∀ X D, K X D → RowNames D u q r b := by
  let dom := fun i => (fun _ D v => InsideTag D (u i) (v 0) : Signal L (Fin 1))
  let test := fun i => (RealFO.subst id (AtTwo (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1)))
    (EqualRows r i))
  have one (i : I) : ∃ p f, A p ∧ ∀ X D, K X D →
      ListImage D (u i) p f (dom i X D) (fun v w =>
        ObjectRow (FlatMatrix D r) i (v 0) = ObjectRow (FlatMatrix D r) i (w 0)) := by
    apply image_of_lists (t := 1) h (tags i) (by decide) (by decide) (dom i)
      (Y := fun X => (I → X) → Prop) (fun _ D v => ObjectRow (FlatMatrix D r) i (v 0))
    · exact ⟨.subst id (fun _ => 0) (u i),fun _ _ _ => Iff.rfl⟩
    · refine ⟨test i,fun X D v w => ?_⟩
      have e : Sum.elim v w ∘ AtTwo (Sum.inl 0) (Sum.inr 0) = AtTwo (v 0) (w 0) := by
        funext z; cases z <;> rfl
      simp only [test,Interp,RealSat,comp_id,e]
      exact (equal_rows D r i _ _).trans Subtype.ext_iff
    · intro X D v m j
      rw [Subsingleton.elim j 0]
      exact m
    intro X D s hs v w _ _ eq
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < s.card by omega)
    rw [Subsingleton.elim j 0] at hj
    rw [eq 0 hj]
  choose q g t mg using one
  let b := fun i => RealFO.subst id (Sum.map (fun _ => ()) id) (g i)
  refine ⟨q,b,t,fun X D m i => ?_⟩
  have a := mg i X D m
  have e (x y) : Interp D (b i) (AtTwo x y) ↔ RuleGraph D (g i) (fun _ => x) y := by
    have u : AtTwo x y ∘ Sum.map (fun _ : Fin 1 => ()) id = Sum.elim (fun _ => x) (Point y) := by
      funext z; cases z <;> rfl
    simp only [b,RuleGraph,Interp,RealSat,comp_id,u]
  refine ⟨fun x y p => a.typed _ _ ((e x y).mp p),?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,z⟩ := a.total (fun _ => x) hx
    exact ⟨y,(e _ _).mpr z⟩
  · intro y hy
    obtain ⟨v,z⟩ := a.onto _ hy
    exact ⟨v 0,(e _ _).mpr (by rwa [show (fun _ : Fin 1 => v 0) = v by
      funext i; rw [Subsingleton.elim i 0]])⟩
  exact fun x y c f hc hf => a.kernel _ _ _ _ ((e _ _).mp hc) ((e _ _).mp hf)

variable {b : I → Bare L TwoRoles}

def LinkedRows (D : StructureOn L X) (b : I → Bare L TwoRoles) (x v : I → X) :=
  ∀ i, Interp D (b i) (AtTwo (x i) (v i))

def RowCall (r : Bare L I) (b : I → Bare L TwoRoles) : Bare L I :=
  .ex (.conj (.allOf fun i => .subst id (AtTwo (Sum.inl i) (Sum.inr i)) (b i))
    (.subst id Sum.inl r))

omit [DecidableEq I] in
theorem row_call (D : StructureOn L X) (r : Bare L I) (b : I → Bare L TwoRoles) (v : I → X) :
    Interp D (RowCall r b) v ↔ ∃ x, LinkedRows D b x v ∧ Interp D r x := by
  refine exists_congr fun x => and_congr (forall_congr' fun i => ?_) Iff.rfl
  have e : Sum.elim x v ∘ AtTwo (Sum.inl i) (Sum.inr i) = AtTwo (x i) (v i) :=
    by funext j; cases j <;> rfl
  simp only [Interp,RealSat,comp_id,e]

omit [Fintype I] in
theorem link_update {x v : I → X} {i : I} {a c : X} (h : LinkedRows D b x v)
    (p : Interp D (b i) (AtTwo a c)) :
    LinkedRows D b (update x i a) (update v i c) := by
  intro j
  by_cases e : j = i
  · subst j; simpa using p
  rw [update_of_ne e,update_of_ne e]
  exact h j

theorem row_call_truth (a : RowNames D u q r b) {x v : I → X} (h : LinkedRows D b x v) :
    Interp D (RowCall r b) v ↔ Interp D r x := by
  rw [row_call]
  refine ⟨?_,fun t => ⟨x,h,t⟩⟩
  rintro ⟨y,g,t⟩
  have eq : FlatMatrix D r y = FlatMatrix D r x :=
    change_equal_rows univ _ _ (fun i _ => Subtype.ext
      (((a i).2.2.2 _ _ _ _ (g i) (h i)).mp rfl)) (by simp)
  exact eq.mp t

theorem row_call_guard (a : RowNames D u q r b) : GuardedOn D q (RowCall r b) := by
  intro v t i
  obtain ⟨x,h,_⟩ := (row_call _ _ _ _).mp t
  exact ((a i).1 _ _ (h i)).2

theorem row_call_low (a : RowNames D u q r b) (low : TypedRank D u r d) :
    TypedRank D q (RowCall r b) d := by
  intro i tree
  apply low i
  refine carry_split (fun y x => Interp D (b i) (AtTwo x y)) ?_ ?_ tree
  · intro y hy
    obtain ⟨x,hx⟩ := (a i).2.2.1 y hy
    exact ⟨x,((a i).1 _ _ hx).1,hx⟩
  rintro v ⟨w,_,hit⟩
  obtain ⟨x,h,_⟩ := (row_call _ _ _ _).mp hit
  refine ⟨x,fun y z _ p => ?_⟩
  have g := link_update h p
  rw [update_idem] at g
  exact (row_call_truth a g).symm

theorem row_call_distinct (a : RowNames D u q r b) (guard : GuardedOn D u r) :
    DistinctRows D q (RowCall r b) := by
  have go (i : I) (x y z t : X) (hx : Interp D (b i) (AtTwo x z))
      (hy : Interp D (b i) (AtTwo y t)) (same : ObjectRow (FlatMatrix D (RowCall r b)) i z =
        ObjectRow (FlatMatrix D (RowCall r b)) i t) (v : I → X)
      (hit : Interp D r (update v i x)) : Interp D r (update v i y) := by
    choose w hw using fun j => (a j).2.1 _ (guard _ hit j)
    have l := link_update (x := update v i x) (v := w) (b := b) hw hx
    have m := link_update (x := update v i x) (v := w) (b := b) hw hy
    rw [update_idem] at l m
    exact (row_call_truth a m).mp ((congrFun same w).mp ((row_call_truth a l).mpr hit))
  intro i z t hz ht e
  obtain ⟨x,hx⟩ := (a i).2.2.1 z hz
  obtain ⟨y,hy⟩ := (a i).2.2.1 t ht
  exact ((a i).2.2.2 _ _ _ _ hx hy).mpr (funext fun v =>
    propext ⟨go i _ _ _ _ hx hy e v,go i _ _ _ _ hy hx e.symm v⟩)

end
end SparseFO
