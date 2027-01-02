module
public import SparseFO.Orbits

@[expose] public section
namespace SparseFO

variable {U B N X : Type} {H : Facts U B N X} {M L : Set X}

/-- The disjoint case uses only two of the four forced links. -/
theorem disjoint_pairs (nd : SparseHost H) (C : Copies H M) (D B' : Copies H L)
    (other : D.part 0 ≠ B'.part 0)
    (left : Linked H M L (C.part 0) (D.part 0))
    (right : Linked H M L (C.part 0) (B'.part 0)) : False :=
  other (links_match nd C D B' left right)

/-- Exactly one common position. The order of displayed roles is the
first exclusive, second exclusive, and common role. -/
theorem one_overlap (nd : SparseHost H) (C A : Copies H M) (D : Copies H L)
    (link : Linked H M L (C.part 0) (D.part 0))
    (other : ∀ i j, C.part i ≠ A.part j) (anchor : ∀ j, A.pt 0 ∉ D.part j)
    (left : C.pt 0 ∈ L) (right : D.pt 0 ∈ M)
    (p q h : X) (T : X → X → X → Prop)
    (vis : ∀ g, Stabilizes H (M ∩ L) g → ∀ x y z, T (g x) (g y) (g z) ↔ T x y z)
    (low : FiniteRank (fun w (z : X × X) => T z.1 z.2 w))
    (cross : q ∈ C.part 0)
    (zero : ¬ T p (D.pt 0) h) (one : T (C.pt 0) q (A.pt 0))
    (a : ∀ g, Auto H g → EventualAnswer A h (fun z => T p (D.pt 0) (g z)))
    (b : ∀ g, Auto H g → EventualAnswer A h (fun z => T (C.pt 0) q (g z)))
    (c : ∀ g, Auto H g → EventualAnswer C p (fun z => T z (D.pt 0) (g h)))
    (d : ∀ g, Auto H g → EventualAnswer D q (fun z => T (C.pt 0) z (g h))) : False := by
  let E := (M ∩ L) ∪ Set.range A.pt
  have left_off (i z) (hz : z ∈ E) : z ∉ C.part i := by
    rcases hz with hz|⟨j,rfl⟩
    · exact fun t => (C.piece i).away t hz.1
    exact components_apart C A other i j (A.inside j)
  have right_off (i z) (hz : z ∈ E) : z ∉ D.part i := by
    rcases hz with hz|⟨j,rfl⟩
    · exact fun t => (D.piece i).away t hz.2
    exact fun t => linked_avoid nd C D A link (other 0) anchor j i ⟨_,A.inside j,t⟩
  have one' : T (C.pt 0) q h := by
    refine (base_test (H := H) (M := M) (fun z x y => T x y z) ?_ A h _ _
      (b _ (auto_identity H)) ?_ ?_).mp one
    · exact fun g ag f z x y => vis g ⟨ag,fun v hv => f v hv.1⟩ x y z
    · exact fun u => piece_disjoint (C.piece 0) (A.piece 0) (other 0 0) ⟨_,C.inside 0,u⟩
    exact fun u => piece_disjoint (C.piece 0) (A.piece 0) (other 0 0) ⟨_,cross,u⟩
  have often (g) (hg : Stabilizes H E g) (n : ℕ) :
      ∃ i ≥ n, g (A.pt i) = A.pt i := ⟨n,le_rfl,hg.2 _ (Or.inr ⟨n,rfl⟩)⟩
  refine orbit_conflict C D E left_off right_off h _ low ?_ (C.pt 0,D.pt 0) ?_ ?_
  · intro g hg
    exact ⟨g.prodCongr g,fun w z => vis g ⟨hg.1,fun v hv => hg.2 v (Or.inl hv)⟩ _ _ w⟩
  · intro g hg out hit
    have eq := fixed_subsequence (R := fun w => T p (D.pt 0) w) (often g hg)
      (a _ (auto_identity H)) (a _ hg.1)
    apply zero
    apply eq.mp
    exact (base_test T (fun t at' f => vis t ⟨at',fun v hv => f v hv.1⟩)
      C p _ _ (c _ hg.1) (fun u => (C.piece 0).away u right) out).mp hit
  intro g hg out
  have eq := fixed_subsequence (R := fun w => T (C.pt 0) q w) (often g hg)
    (b _ (auto_identity H)) (b _ hg.1)
  exact (base_test (fun y x z => T x y z)
    (fun t at' f y x z => vis t ⟨at',fun v hv => f v hv.2⟩ x y z)
    D q _ _ (d _ hg.1) (fun u => (D.piece 0).away u left) out).mpr (eq.mpr one')

theorem same_pair (nd : SparseHost H) (C A : Copies H M) (D B' : Copies H L)
    (same : C.pt 0 = D.pt 0) (also : A.pt 0 = B'.pt 0)
    (ca : ∀ i j, C.part i ≠ A.part j) (db : ∀ i j, D.part i ≠ B'.part j)
    (p q r s : X) (mp : p ∈ M) (mq : q ∈ M) (lr : r ∈ L)
    (T : X → X → Prop)
    (vis : ∀ g, Stabilizes H (M ∩ L) g → ∀ x y, T (g x) (g y) ↔ T x y)
    (low : FiniteRank (fun w z => T z w))
    (zero : ¬ T p (A.pt 0)) (zero' : ¬ T (C.pt 0) q)
    (one : T r (B'.pt 0)) (one' : T (D.pt 0) s) (both : T r s)
    (cross : ¬ T p s)
    (c : ∀ g, Auto H g → EventualAnswer C p (fun z => T z (g s)))
    (d : ∀ g, Auto H g → EventualAnswer D r (fun z => T z (g s)))
    (dq : EventualAnswer D r (fun z => T z q))
    (ar : EventualAnswer A q (T r))
    (bp : ∀ g, Auto H g → EventualAnswer B' s (T (g p)))
    (br : ∀ g, Auto H g → EventualAnswer B' s (T (g r))) : False := by
  have lm (g) (a : Auto H g) (f : ∀ z ∈ M, g z = z) :=
    vis g ⟨a,fun z hz => f z hz.1⟩
  have ll (g) (a : Auto H g) (f : ∀ z ∈ L, g z = z) :=
    vis g ⟨a,fun z hz => f z hz.2⟩
  have inC : s ∈ C.part 0 := by
    by_contra no
    exact cross ((off_line C T lm p s (c _ (auto_identity H)) no).mp (same.symm ▸ one'))
  have meets : Meets (C.part 0) (D.part 0) := ⟨_,C.inside 0,same.symm ▸ D.inside 0⟩
  have hit : Meets (D.part 0) M := by
    by_contra no
    have sub := piece_subset (D.piece 0) (C.piece 0)
      ⟨_,D.inside 0,same ▸ C.inside 0⟩ no
    have bad : ¬ T r q := fun h => zero' (same.symm ▸
      (off_line D T ll r q dq (fun u => no ⟨q,u,mq⟩)).mpr h)
    have inside : r ∈ A.part 0 := by
      by_contra out
      exact bad ((off_line A (flip T) (fun g a f x y => lm g a f y x) q r ar out).mp
        (show T r (A.pt 0) from also.symm ▸ one))
    obtain ⟨g,ag,_,_,move,_,fix⟩ := component_swap C (show 0 ≠ 1 by decide)
    have f (z) (hz : z ∈ M) : g z = z := fix z
      (fun h => (C.piece 0).away h hz) (fun h => (C.piece 1).away h hz)
    have gr := fix r (components_apart C A ca 0 0 inside) (components_apart C A ca 1 0 inside)
    have out : g s ∉ C.part 0 := fun h => Nat.zero_ne_one (C.apart h (move _ inC))
    have x := lm g ag f p s
    have y := lm g ag f r s
    rw [f p mp] at x
    rw [gr] at y
    have ok := (off_line D T ll r _ (d g ag) (fun h => out (sub h))).mpr (y.mpr both)
    rw [← same] at ok
    exact cross (x.mp ((off_line C T lm p _ (c g ag) out).mp ok))
  have near := first_contact (C.piece 0) (D.piece 0) meets hit
  have apart (i : ℕ) : ¬ Meets (C.part i) (B'.part 0) := by
    rintro ⟨z,h,k⟩
    by_cases m : Meets (B'.part 0) M
    · obtain ⟨u,hu,bu⟩ := copy_touches C 0 i near
      obtain ⟨v,hv,bv⟩ := first_contact (C.piece i) (B'.piece 0) ⟨z,h,k⟩ m
      exact db 0 0 (unique_contact nd C D B' i 0 0 bu bv hu hv)
    have sub := piece_subset (B'.piece 0) (A.piece 0)
      ⟨_,B'.inside 0,also ▸ A.inside 0⟩ m
    exact components_apart C A ca i 0 (sub k) h
  let E := (M ∩ L) ∪ B'.part 0
  have left (i z) (hz : z ∈ E) : z ∉ C.part i :=
    fun h => hz.elim (fun v => (C.piece i).away h v.1) (fun v => apart i ⟨z,h,v⟩)
  have right (i z) (hz : z ∈ E) : z ∉ D.part i :=
    hz.elim (fun v h => (D.piece i).away h v.2) (components_apart D B' db i 0)
  have keep (g) (hg : Stabilizes H E g) (z : X)
      (ev : ∀ f, Auto H f → EventualAnswer B' s (T (f z))) (out : z ∉ B'.part 0) :
      T z (g s) ↔ T z (B'.pt 0) := by
    have inv : g.symm z ∉ B'.part 0 := by
      intro h
      have e := hg.2 _ (Or.inr h)
      rw [g.apply_symm_apply] at e
      exact out (e.symm ▸ h)
    have eq := off_line B' (flip T) (fun f af u x y => ll f af u y x)
      s _ (ev g.symm (auto_inverse hg.1)) inv
    have act := vis g ⟨hg.1,fun y hy => hg.2 y (Or.inl hy)⟩ (g.symm z)
    have a := act s
    have b := act (B'.pt 0)
    rw [g.apply_symm_apply] at a b
    rw [hg.2 _ (Or.inr (B'.inside 0))] at b
    exact a.trans (eq.symm.trans b.symm)
  refine orbit_conflict C D E left right s _ low ?_ (C.pt 0) ?_ ?_
  · exact fun g hg => ⟨g,fun w z => vis g ⟨hg.1,fun y hy => hg.2 y (Or.inl hy)⟩ z w⟩
  · intro g hg out yes
    have h := (off_line C T lm p _ (c _ hg.1) out).mp yes
    by_cases e : p ∈ B'.part 0
    · have eq := vis g ⟨hg.1,fun y hy => hg.2 y (Or.inl hy)⟩ p s
      rw [hg.2 p (Or.inr e)] at eq
      exact cross (eq.mp h)
    exact zero (also.symm ▸ (keep g hg p bp e).mp h)
  intro g hg out
  rw [same]
  exact (off_line D T ll r _ (d _ hg.1) out).mpr
    ((keep g hg r br (fun h => (B'.piece 0).away h lr)).mpr one)

end SparseFO
