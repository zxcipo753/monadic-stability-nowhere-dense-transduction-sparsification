module
public import SparseFO.Intersections

@[expose] public section
open scoped Classical
open Finset
namespace SparseFO

variable {U B N X : Type} {H : Facts U B N X} {M L : Set X}
  {C : Copies H M} {D : Copies H L} {p q : X} {R : X → Prop} {F : Finset X}

/-- The other arguments in a visible test, including a promotion, are fixed. -/
def SupportedTest (H : Facts U B N X) (F : Finset X) (R : X → Prop) :=
  ∀ g, Auto H g → (∀ x ∈ F, g x = x) → ∀ y, R (g y) ↔ R y

def EventualAnswer (C : Copies H M) (p : X) (R : X → Prop) :=
  ∃ k, ∀ i ≥ k, R (C.pt i) ↔ R p

theorem auto_identity (H : Facts U B N X) : Auto H (Equiv.refl X) :=
  ⟨fun _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

theorem formula_supported {n : ℕ} (φ : Sentence U B N (n+1)) (v : Fin n → X) :
    SupportedTest H (univ.image v) (fun y => Sat H φ (Fin.cons y v)) := by
  intro g a fix y
  have eq : Fin.cons (g y) v = g ∘ Fin.cons y v := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using (fix _ (mem_image_of_mem v (mem_univ i))).symm
  change Sat H φ (Fin.cons (g y) v) ↔ _
  rw [eq]
  exact auto_formula a _ _

theorem replace_off (visible : SupportedTest H F R) (ans : EventualAnswer C p R)
    (avoid : ∀ x ∈ F, x ∉ C.part 0) : R (C.pt 0) ↔ R p := by
  obtain ⟨k,e⟩ := ans
  obtain ⟨j,hj⟩ := tail_clear F C.part C.apart
  obtain ⟨g,a,_,send,_,_,fix⟩ := component_swap C (show 0 ≠ k+j+1 by omega)
  have u := visible g a (fun z hz => fix z (avoid z hz) (hj _ (by omega) z hz)) (C.pt 0)
  rw [send] at u
  exact u.symm.trans (e _ (by omega))

theorem fixed_subsequence {g : Equiv.Perm X}
    (often : ∀ k, ∃ i ≥ k, g (C.pt i) = C.pt i)
    (a : EventualAnswer C p R) (b : EventualAnswer C p (R ∘ g)) : R (g p) ↔ R p := by
  obtain ⟨j,h⟩ := a
  obtain ⟨k,t⟩ := b
  obtain ⟨i,u,e⟩ := often (j+k)
  have v := t i (by omega)
  simp only [Function.comp_apply,e] at v
  exact v.symm.trans (h i (by omega))

theorem cross_answers (C : Copies H M) (D : Copies H L) (p q : X)
    (R : X → X → Prop) (F : Finset X)
    (vis : ∀ g, Auto H g → (∀ x ∈ F, g x = x) → ∀ x y, R (g x) (g y) ↔ R x y)
    (off : ∀ x ∈ F, x ∉ C.part 0 ∧ x ∉ D.part 0)
    (a : EventualAnswer C p (fun x => R x q)) (b : EventualAnswer D q (R p))
    (zero : ¬ R p (D.pt 0)) (one : R (C.pt 0) q) :
    (¬ R p q → q ∈ C.part 0) ∧ (R p q → p ∈ D.part 0) := by
  constructor
  · intro h
    by_contra m
    apply h
    refine (replace_off (F := insert q F) ?_ a ?_).mp one
    · intro g ag f x
      simpa only [f q (mem_insert_self _ _)] using
        vis g ag (fun z hz => f z (mem_insert.mpr (Or.inr hz))) x q
    · intro z hz
      rcases mem_insert.mp hz with rfl|e
      · exact m
      exact (off z e).1
  intro h
  by_contra m
  apply zero
  refine (replace_off (F := insert p F) ?_ b ?_).mpr h
  · intro g ag f x
    simpa only [f p (mem_insert_self _ _)] using
      vis g ag (fun z hz => f z (mem_insert.mpr (Or.inr hz))) p x
  intro z hz
  rcases mem_insert.mp hz with rfl|e
  · exact m
  exact (off z e).2

theorem unlinked_fixed (C : Copies H M) (D : Copies H L)
    (a : Meets (C.part 0) L) (b : Meets (D.part 0) M)
    (none : ¬ Linked H M L (C.part 0) (D.part 0)) (i j : ℕ)
    {g : Equiv.Perm X} (fix : ∀ z, z ∉ C.part i → z ∉ C.part j → g z = z) :
    ∀ k, ∃ l ≥ k, g (D.pt l) = D.pt l := by
  have bound (u : ℕ) : ∃ m, ∀ l ≥ m, D.pt l ∉ C.part u := by
    by_cases h : ∃ v, D.pt v ∈ C.part u
    · obtain ⟨v,hv⟩ := h
      refine ⟨v+1,fun l hl hl' => ?_⟩
      have := unlinked_unique C D a b none ⟨_,hv,D.inside v⟩ ⟨_,hl',D.inside l⟩
      omega
    exact ⟨0,fun l _ e => h ⟨l,e⟩⟩
  obtain ⟨s,hs⟩ := bound i
  obtain ⟨t,ht⟩ := bound j
  exact fun k => ⟨k+s+t,by omega,fix _ (hs _ (by omega)) (ht _ (by omega))⟩

/-- A three-position slice. All other positions are fixed in the first base.
The arguments of T are the exclusive role, its companion and the opposite
exclusive role. Profiles and original entries use the actual visible tags. -/
structure ThirdTest (C A : Copies H M) (D : Copies H L) (p h q : X)
    (T : X → X → X → Prop) : Prop where
  first : p ∈ M
  second : h ∈ M
  separate : C.part 0 ≠ A.part 0
  visible : ∀ g, Auto H g → (∀ z ∈ M, g z = z) →
    ∀ x y z, T (g x) (g y) (g z) ↔ T x y z
  line₁ : ∀ g, Auto H g → (∀ z ∈ M, g z = z) →
    EventualAnswer C p (fun x => T x h (g q))
  initial : EventualAnswer C p (fun x => T x (A.pt 0) q)
  line₂ : ∀ x, x = C.pt 0 ∨ x = p → EventualAnswer A h (fun y => T x y q)
  line₃ : ∀ g, Auto H g → EventualAnswer D q (fun z => T (C.pt 0) h (g z))

theorem base_test (T : X → X → X → Prop)
    (vis : ∀ g, Auto H g → (∀ z ∈ M, g z = z) →
      ∀ x y z, T (g x) (g y) (g z) ↔ T x y z)
    (C : Copies H M) (p y z : X) (a : EventualAnswer C p (fun x => T x y z))
    (hy : y ∉ C.part 0) (hz : z ∉ C.part 0) : T (C.pt 0) y z ↔ T p y z := by
  obtain ⟨k,e⟩ := a
  obtain ⟨j,hj⟩ := tail_clear {y,z} C.part C.apart
  obtain ⟨g,b,_,s,_,_,fix⟩ := component_swap C (show 0 ≠ k+j+1 by omega)
  have f (v) (hv : v ∈ M) : g v = v := fix v
    (fun w => (C.piece 0).away w hv) (fun w => (C.piece _).away w hv)
  have u := vis g b f (C.pt 0) y z
  rw [s,fix y hy (hj _ (by omega) y (by simp)),fix z hz (hj _ (by omega) z (by simp))] at u
  exact u.symm.trans (e _ (by omega))

theorem exclusive_side {A : Copies H M} {h : X} {T : X → X → X → Prop}
    (data : ThirdTest C A D p h q T) (a : Meets (C.part 0) L) (b : Meets (D.part 0) M)
    (none : ¬ Linked H M L (C.part 0) (D.part 0)) :
    T (C.pt 0) (A.pt 0) q ↔ T p (A.pt 0) q := by
  by_cases here : q ∈ C.part 0
  · obtain ⟨g,ag,_,_,send,_,fix⟩ := component_swap C (show 0 ≠ 1 by decide)
    have f (v) (hv : v ∈ M) : g v = v := fix v
      (fun w => (C.piece 0).away w hv) (fun w => (C.piece 1).away w hv)
    have hold := unlinked_fixed C D a b none 0 1 fix
    have eq := fixed_subsequence (R := fun z => T (C.pt 0) h z) hold
      (data.line₃ _ (auto_identity H)) (data.line₃ g ag)
    have dis := piece_disjoint (C.piece 0) (A.piece 0) data.separate
    have change (x) (hx : x = C.pt 0 ∨ x = p) : T x (A.pt 0) q ↔ T x h q := by
      apply base_test (H := H) (M := M) (fun y x z => T x y z)
        (fun t u v y x z => data.visible t u v x y z) A h x q (data.line₂ x hx)
      · rcases hx with rfl|rfl
        · exact fun w => dis ⟨_,C.inside 0,w⟩
        exact fun w => (A.piece 0).away w data.first
      exact fun w => dis ⟨_,here,w⟩
    have tr := data.visible g ag f p h q
    rw [f p data.first,f h data.second] at tr
    have out : g q ∉ C.part 0 := fun hq => Nat.zero_ne_one (C.apart hq (send q here))
    exact (change _ (Or.inl rfl)).trans (eq.symm.trans
      ((base_test T data.visible C p h _ (data.line₁ g ag f)
        (fun w => (C.piece 0).away w data.second) out).trans
          (tr.trans (change _ (Or.inr rfl)).symm)))
  exact base_test T data.visible C p _ _ data.initial
    (fun w => piece_disjoint (C.piece 0) (A.piece 0) data.separate ⟨_,w,A.inside 0⟩) here

theorem exclusive_link {A : Copies H M} {B' : Copies H L} {h k : X}
    {T S : X → X → X → Prop} (left : ThirdTest C A D p h q T)
    (right : ThirdTest D B' C q k p S)
    (x : C.pt 0 ∈ L) (y : D.pt 0 ∈ M)
    (agree : T p (A.pt 0) q ↔ S q (B'.pt 0) p)
    (opposite : ¬ (T (C.pt 0) (A.pt 0) q ↔ S (D.pt 0) (B'.pt 0) p)) :
    Linked H M L (C.part 0) (D.part 0) := by
  by_contra none
  have a : Meets (C.part 0) L := ⟨_,C.inside 0,x⟩
  have b : Meets (D.part 0) M := ⟨_,D.inside 0,y⟩
  have flip := mt (link_flip (D.piece 0) (C.piece 0)) none
  exact opposite ((exclusive_side left a b none).trans
    (agree.trans (exclusive_side right b a flip).symm))

end SparseFO
