module
public import SparseFO.Graph
public import SparseFO.Fans

@[expose] public section
open scoped Classical
namespace SparseFO

variable {U B N X : Type} {H : Facts U B N X} {M P Q : Set X} {x y : X}

def VisibleEdge (H : Facts U B N X) (x y : X) :=
  x ≠ y ∧ ∃ b, H.binary b x y ∨ H.binary b y x

theorem visible_symm (h : VisibleEdge H x y) : VisibleEdge H y x := by
  obtain ⟨ne,b,e⟩ := h
  exact ⟨Ne.symm ne,b,e.symm⟩

def Auto (H : Facts U B N X) (g : Equiv.Perm X) :=
  (∀ u x, H.unary u (g x) ↔ H.unary u x) ∧
  (∀ b x y, H.binary b (g x) (g y) ↔ H.binary b x y)

theorem auto_inverse {g : Equiv.Perm X} (a : Auto H g) : Auto H g.symm := by
  constructor
  · intro u x
    simpa using (a.1 u (g.symm x)).symm
  · intro b x y
    simpa using (a.2 b (g.symm x) (g.symm y)).symm

theorem auto_compose {g f : Equiv.Perm X} (a : Auto H g) (b : Auto H f) :
    Auto H (g.trans f) :=
  ⟨fun u x => (b.1 u _).trans (a.1 u x),fun i x y => (b.2 i _ _).trans (a.2 i x y)⟩

theorem auto_edge {g : Equiv.Perm X} (a : Auto H g) (h : VisibleEdge H x y) :
    VisibleEdge H (g x) (g y) := by
  obtain ⟨ne,b,e⟩ := h
  exact ⟨g.injective.ne ne,b,e.imp (a.2 b _ _).mpr (a.2 b _ _).mpr⟩

theorem auto_formula {g : Equiv.Perm X} (a : Auto H g) {n : ℕ}
    (φ : Sentence U B N n) (v : Fin n → X) : Sat H φ (g ∘ v) ↔ Sat H φ v := by
  induction φ with
  | eq i j => exact g.injective.eq_iff
  | unary u i => exact a.1 u _
  | binary b i j => exact a.2 b _ _
  | bit _ => exact Iff.rfl
  | neg _ ih => exact not_congr (ih _)
  | conj _ _ ih jh => exact and_congr (ih _) (jh _)
  | ex φ ih =>
    have hg (x : X) : g ∘ Fin.cons x v = Fin.cons (g x) (g ∘ v) := by
      funext i
      cases i using Fin.cases <;> simp
    simp only [Sat]
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨g.symm y,(ih _).mp ?_⟩
      rwa [hg, g.apply_symm_apply]
    · rintro ⟨x,hx⟩
      refine ⟨g x,?_⟩
      rw [← hg]
      exact (ih _).mpr hx

/-- A connected, edge-closed part of the induced graph outside a base. -/
structure Piece (H : Facts U B N X) (M P : Set X) : Prop where
  away : ∀ ⦃x⦄, x ∈ P → x ∉ M
  closed : ∀ ⦃x y⦄, x ∈ P → VisibleEdge H x y → y ∉ M → y ∈ P
  paths : ∀ ⦃x y⦄, x ∈ P → y ∈ P → ∃ r, Within (VisibleEdge H) (· ∈ P) x r y

def Meets (P Q : Set X) := ∃ x, x ∈ P ∧ x ∈ Q

def Boundary (H : Facts U B N X) (M P : Set X) (y : X) :=
  y ∈ M ∧ ∃ x ∈ P, VisibleEdge H x y

theorem piece_induction (p : Piece H M P) {R : X → Prop} (hx : x ∈ P) (h : R x)
    (step : ∀ ⦃u v⦄, u ∈ P → R u → v ∈ P → VisibleEdge H u v → R v)
    (hy : y ∈ P) : R y := by
  obtain ⟨r,w⟩ := p.paths hx hy
  clear hy
  induction r generalizing y with
  | zero => exact w.2 ▸ h
  | succ r ih =>
    rcases w with w|⟨hv,z,hz,e⟩
    · exact ih w
    exact step (within_end hz) (ih hz) hv e

theorem piece_map (p : Piece H M P) (q : Piece H M Q) {g : Equiv.Perm X} (a : Auto H g)
    (fix : ∀ z ∈ M, g z = z) (hx : x ∈ P) (gx : g x ∈ Q) (hy : y ∈ P) : g y ∈ Q := by
  refine piece_induction p (R := fun z => g z ∈ Q) hx gx ?_ hy
  intro u v _ hu hv e
  apply q.closed hu (auto_edge a e)
  intro bad
  exact p.away hv (g.injective (fix _ bad) ▸ bad)

/-- The data after identifying the visible models. The maps need only move
the first point and fix the base. They need not have small support. -/
structure Copies (H : Facts U B N X) (M : Set X) where
  pt : ℕ → X
  part : ℕ → Set X
  inside : ∀ i, pt i ∈ part i
  piece : ∀ i, Piece H M (part i)
  apart : ∀ ⦃i j z⦄, z ∈ part i → z ∈ part j → i = j
  move : ∀ i, ∃ g, Auto H g ∧ (∀ z ∈ M, g z = z) ∧ g (pt 0) = pt i

theorem between_copies (C : Copies H M) (i j : ℕ) :
    ∃ g, Auto H g ∧ (∀ z ∈ M, g z = z) ∧ g (C.pt i) = C.pt j ∧
      (∀ z ∈ C.part i, g z ∈ C.part j) ∧ ∀ z ∈ C.part j, g.symm z ∈ C.part i := by
  obtain ⟨f,a,h,e⟩ := C.move i
  obtain ⟨g,b,k,d⟩ := C.move j
  let t := f.symm.trans g
  have at' : Auto H t := auto_compose (auto_inverse a) b
  have fix (z) (hz : z ∈ M) : t z = z := by
    have : f.symm z = z := f.symm_apply_eq.mpr (h z hz).symm
    exact (congrArg g this).trans (k z hz)
  have send : t (C.pt i) = C.pt j := by simp [t,← e,d]
  refine ⟨t,at',fix,send,fun _ hz => piece_map (C.piece i) (C.piece j) at' fix
    (C.inside i) (send.symm ▸ C.inside j) hz,?_⟩
  intro z hz
  apply piece_map (C.piece j) (C.piece i) (auto_inverse at')
    (fun v hv => t.symm_apply_eq.mpr (fix v hv).symm) (C.inside j) _ hz
  rw [← send, t.symm_apply_apply]
  exact C.inside i

theorem equal_boundary (C : Copies H M) (i j : ℕ) (z : X) :
    Boundary H M (C.part i) z ↔ Boundary H M (C.part j) z := by
  suffices h : ∀ i j, Boundary H M (C.part i) z → Boundary H M (C.part j) z from
    ⟨h i j,h j i⟩
  rintro i j ⟨hz,x,hx,e⟩
  obtain ⟨g,a,fix,_,send,_⟩ := between_copies C i j
  exact ⟨hz,g x,send _ hx,fix _ hz ▸ auto_edge a e⟩

theorem component_swap (C : Copies H M) {i j : ℕ} (ne : i ≠ j) :
    ∃ t : Equiv.Perm X, Auto H t ∧ Function.Involutive t ∧
      t (C.pt i) = C.pt j ∧ (∀ z ∈ C.part i, t z ∈ C.part j) ∧
      (∀ z ∈ C.part j, t z ∈ C.part i) ∧
      ∀ z, z ∉ C.part i → z ∉ C.part j → t z = z := by
  obtain ⟨g,a,fix,send,ij,ji⟩ := between_copies C i j
  let t := fun z => if z ∈ C.part i then g z else if z ∈ C.part j then g.symm z else z
  have ti (z) (hz : z ∈ C.part i) : t z = g z := by simp [t,hz]
  have tj (z) (hz : z ∈ C.part j) : t z = g.symm z := by
    simp [t,hz,show z ∉ C.part i from fun f => ne (C.apart f hz)]
  have idle (z) (hi : z ∉ C.part i) (hj : z ∉ C.part j) : t z = z := by simp [t,hi,hj]
  have inv : Function.Involutive t := by
    intro z
    by_cases h : z ∈ C.part i
    · rw [ti _ h,tj _ (ij _ h),g.symm_apply_apply]
    by_cases k : z ∈ C.part j
    · rw [tj _ k,ti _ (ji _ k),g.apply_symm_apply]
    rw [idle _ h k,idle _ h k]
  refine ⟨⟨t,t,inv,inv⟩,?_,inv,(ti _ (C.inside i)).trans send,
    ?_,?_,idle⟩
  case refine_2 =>
    intro z hz
    change t z ∈ _
    rw [ti _ hz]
    exact ij _ hz
  case refine_3 =>
    intro z hz
    change t z ∈ _
    rw [tj _ hz]
    exact ji _ hz
  have base (z) (hz : z ∈ M) : t z = z :=
    idle _ (fun h => (C.piece i).away h hz) (fun h => (C.piece j).away h hz)
  constructor
  · intro u x
    change H.unary u (t x) ↔ _
    by_cases h : x ∈ C.part i
    · rw [ti _ h,a.1]
    by_cases k : x ∈ C.part j
    · rw [tj _ k,(auto_inverse a).1]
    rw [idle _ h k]
  intro b x y
  have both (x y) (e : H.binary b x y) : H.binary b (t x) (t y) := by
    have next (k) (hx : x ∈ C.part k) (hy : y ∉ C.part k) : y ∈ M := by
      by_contra m
      exact hy ((C.piece k).closed hx ⟨fun d => hy (d ▸ hx),b,Or.inl e⟩ m)
    have prev (k) (hy : y ∈ C.part k) (hx : x ∉ C.part k) : x ∈ M := by
      by_contra m
      exact hx ((C.piece k).closed hy ⟨fun d => hx (d ▸ hy),b,Or.inr e⟩ m)
    have aux (k) (f : Equiv.Perm X) (af : Auto H f) (ff : ∀ z ∈ M, f z = z)
        (eq : ∀ z ∈ C.part k, t z = f z)
        (one : x ∈ C.part k ∨ y ∈ C.part k) : H.binary b (t x) (t y) := by
      have tx : t x = f x := by
        by_cases h : x ∈ C.part k
        · exact eq _ h
        have m := prev k (one.resolve_left h) h
        exact (base x m).trans (ff x m).symm
      have ty : t y = f y := by
        by_cases h : y ∈ C.part k
        · exact eq _ h
        have m := next k (one.resolve_right h) h
        exact (base y m).trans (ff y m).symm
      rw [tx,ty]
      exact (af.2 b x y).mpr e
    by_cases h : x ∈ C.part i ∨ y ∈ C.part i
    · exact aux i g a fix ti h
    by_cases k : x ∈ C.part j ∨ y ∈ C.part j
    · exact aux j g.symm (auto_inverse a) (fun z hz => g.symm_apply_eq.mpr (fix z hz).symm) tj k
    rwa [idle x (mt Or.inl h) (mt Or.inl k),idle y (mt Or.inr h) (mt Or.inr k)]
  refine ⟨fun e => ?_,both x y⟩
  have h := both (t x) (t y) e
  rwa [inv x,inv y] at h

end SparseFO
