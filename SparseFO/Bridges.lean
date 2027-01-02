module
public import SparseFO.Swaps

@[expose] public section
open scoped Classical
open Finset
namespace SparseFO

variable {U B N X I : Type} {H : Facts U B N X} {M : Set X}
  {x y : X} {r : ℕ} {E : X → X → Prop}

theorem tail_clear (F : Finset X) (P : ℕ → Set X)
    (sep : ∀ ⦃i j z⦄, z ∈ P i → z ∈ P j → i = j) :
    ∃ k : ℕ, ∀ i ≥ k, ∀ z ∈ F, z ∉ P i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x F _ ih =>
    obtain ⟨k,hk⟩ := ih
    by_cases h : ∃ j, x ∈ P j
    · obtain ⟨j,hj⟩ := h
      refine ⟨k+j+1,fun i hi z hz => ?_⟩
      rcases mem_insert.mp hz with rfl|a
      · exact fun b => (show j ≠ i by omega) (sep hj b)
      exact hk i (by omega) z a
    exact ⟨k,fun i hi z hz => (mem_insert.mp hz).elim
      (fun eq e => h ⟨i,eq ▸ e⟩) (hk i hi z)⟩

theorem pick_disjoint [Fintype I] (R : I → Finset X → Prop)
    (h : ∀ i (F : Finset X), ∃ S, R i S ∧ Disjoint S F) (F : Finset X) :
    ∃ A : I → Finset X, (∀ i, R i (A i) ∧ Disjoint (A i) F) ∧
      ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
  classical
  suffices aux : ∀ t : Finset I, ∃ A : I → Finset X,
      (∀ i ∈ t, R i (A i) ∧ Disjoint (A i) F) ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (A i) (A j) by
    obtain ⟨A,a,d⟩ := aux univ
    exact ⟨A,fun i => a i (mem_univ i),fun i j => d i (mem_univ i) j (mem_univ j)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨A,a,d⟩ := ih
    obtain ⟨S,u,v⟩ := h i (F ∪ t.biUnion A)
    have ds (j) (hj : j ∈ t) : Disjoint S (A j) :=
      disjoint_left.mpr fun _ hx hy => disjoint_left.mp v hx
        (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hy⟩))
    let B' := Function.update A i S
    have eq (j) (hj : j ∈ t) : B' j = A j := Function.update_of_ne
      (show j ≠ i from fun e => hi (e ▸ hj)) _ _
    have ei : B' i = S := Function.update_self _ _ _
    refine ⟨B',?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [ei]
        exact ⟨u,(disjoint_union_right.mp v).1⟩
      rw [eq j hj]
      exact a j hj
    intro j hj k hk ne
    rcases mem_insert.mp hj with h1|hj' <;> rcases mem_insert.mp hk with h2|hk'
    · exact (ne (h1.trans h2.symm)).elim
    · rw [h1,ei,eq _ hk']
      exact ds _ hk'
    · rw [h2,ei,eq _ hj']
      exact (ds _ hj').symm
    rw [eq _ hj',eq _ hk']
    exact d _ hj' _ hk' ne

/-- An interior set has bounded walks from the left endpoint to all its
vertices and contains a neighbor of the right endpoint. -/
def Bridge (E : X → X → Prop) (r : ℕ) (x y : X) (S : Finset X) :=
  (∀ z ∈ S, Within E (fun v => v = x ∨ v ∈ S) x r z) ∧ ∃ z ∈ S, E z y

def ManyBridges (E : X → X → Prop) (r : ℕ) (x y : X) :=
  ∀ F : Finset X, ∃ S, Bridge E r x y S ∧ Disjoint S F

theorem finite_walk {P : Set X} {z : X} (ex : E x y) (w : Within E (· ∈ P) y r z) :
    ∃ S : Finset X, z ∈ S ∧ (∀ v ∈ S, v ∈ P) ∧
      ∀ v ∈ S, Within E (fun u => u = x ∨ u ∈ S) x (r+1) v := by
  induction r generalizing z with
  | zero =>
    refine ⟨{y},mem_singleton.mpr w.2.symm,?_,?_⟩
    · simpa using w.1
    intro v hv
    rw [mem_singleton.mp hv]
    exact Or.inr ⟨Or.inr (mem_singleton_self _),x,⟨Or.inl rfl,rfl⟩,ex⟩
  | succ r ih =>
    rcases w with w|⟨hz,u,hu,e⟩
    · obtain ⟨S,h,a,b⟩ := ih w
      exact ⟨S,h,a,fun v hv => Or.inl (b v hv)⟩
    obtain ⟨S,h,a,b⟩ := ih hu
    have old (v) (hv : v ∈ S) :
        Within E (fun t => t = x ∨ t ∈ insert z S) x (r+1) v :=
      within_mono (b v hv) fun _ => Or.imp_right (fun hv => mem_insert.mpr (Or.inr hv))
    refine ⟨insert z S,mem_insert_self _ _,?_,?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact hz
      exact a v hv
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact Or.inr ⟨Or.inr (mem_insert_self _ _),u,old _ h,e⟩
    exact Or.inl (old _ hv)

theorem mapped_walk {P Q : Set X} {g : Equiv.Perm X} (a : Auto H g)
    (send : ∀ z ∈ P, g z ∈ Q) (w : Within (VisibleEdge H) (· ∈ P) x r y) :
    Within (VisibleEdge H) (· ∈ Q) (g x) r (g y) := by
  induction r generalizing y with
  | zero => exact ⟨send _ w.1,congrArg g w.2⟩
  | succ r ih =>
    rcases w with w|⟨hy,z,hz,e⟩
    · exact Or.inl (ih w)
    exact Or.inr ⟨send _ hy,_,ih hz,auto_edge a e⟩

theorem copies_bridges (C : Copies H M) (i : ℕ) (a : Boundary H M (C.part i) x)
    (b : Boundary H M (C.part i) y) : ∃ r, ManyBridges (VisibleEdge H) r x y := by
  obtain ⟨mx,u,hu,eu⟩ := a
  obtain ⟨my,v,hv,ev⟩ := b
  obtain ⟨r,w⟩ := (C.piece i).paths hu hv
  refine ⟨r+1,fun F => ?_⟩
  obtain ⟨j,hj⟩ := tail_clear F C.part C.apart
  obtain ⟨g,ag,hg,_,f,_⟩ := between_copies C i j
  have left := auto_edge ag (visible_symm eu)
  have right := auto_edge ag ev
  rw [hg _ mx] at left
  rw [hg _ my] at right
  obtain ⟨S,z,t,p⟩ := finite_walk left (mapped_walk ag f w)
  exact ⟨S,⟨p,_,z,right⟩,disjoint_left.mpr fun _ h k => hj j le_rfl _ k (t _ h)⟩

theorem move_bridges {g : Equiv.Perm X} (a : Auto H g)
    (b : ManyBridges (VisibleEdge H) r x y) : ManyBridges (VisibleEdge H) r (g x) (g y) := by
  intro F
  obtain ⟨S,⟨w,z,hz,e⟩,d⟩ := b (F.image g.symm)
  refine ⟨S.image g,⟨?_,_,mem_image_of_mem g hz,auto_edge a e⟩,?_⟩
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact mapped_walk (P := {t | t = x ∨ t ∈ S}) (Q := {t | t = g x ∨ t ∈ S.image g})
      a (fun _ h => Or.imp (congrArg g) (mem_image_of_mem g) h) (w _ hv)
  apply disjoint_left.mpr
  intro u hu h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  exact disjoint_left.mp d hv (mem_image.mpr ⟨_,h,g.symm_apply_apply _⟩)

theorem bridges_minor {n : ℕ} (l t : Fin n → X) (li : Function.Injective l)
    (ti : Function.Injective t) (diff : ∀ i j, l i ≠ t j)
    (many : ∀ i j, ManyBridges E r (l i) (t j)) : CliqueMinor E (r+1) n := by
  let F := univ.image l ∪ univ.image t
  obtain ⟨A,ha,dis⟩ := pick_disjoint
    (fun p : Fin n × Fin n => Bridge E r (l p.1) (t p.2)) (fun p => many p.1 p.2) F
  let S := fun i z => z = l i ∨ z = t i ∨ ∃ j, z ∈ A (i,j)
  have left (i) : l i ∈ F := mem_union_left _ (mem_image_of_mem l (mem_univ i))
  have right (i) : t i ∈ F := mem_union_right _ (mem_image_of_mem t (mem_univ i))
  have out {p z} (h : z ∈ A p) : z ∉ F := fun f => disjoint_left.mp (ha p).2 h f
  have reach (i j z) (h : z ∈ A (i,j)) : Within E (S i) (l i) r z :=
    within_mono ((ha (i,j)).1.1 _ h) fun _ => Or.imp_right (fun hv => Or.inr ⟨j,hv⟩)
  refine ⟨S,l,fun _ => Or.inl rfl,?_,?_,?_⟩
  · intro i j z h k
    rcases h with h|h|⟨u,h⟩ <;> rcases k with k|k|⟨v,k⟩
    · exact li (h.symm.trans k)
    · exact (diff i j (h.symm.trans k)).elim
    · exact (out k (h.symm ▸ left i)).elim
    · exact (diff j i (k.symm.trans h)).elim
    · exact ti (h.symm.trans k)
    · exact (out k (h.symm ▸ right i)).elim
    · exact (out h (k.symm ▸ left j)).elim
    · exact (out h (k.symm ▸ right j)).elim
    exact Classical.byContradiction fun ne =>
      disjoint_left.mp (dis (i,u) (j,v) (fun eq => ne (congrArg Prod.fst eq))) h k
  · intro i z hz
    rcases hz with rfl|rfl|⟨j,h⟩
    · exact within_longer (r := 0) ⟨Or.inl rfl,rfl⟩ (Nat.zero_le _)
    · obtain ⟨v,h,e⟩ := (ha (i,i)).1.2
      exact Or.inr ⟨Or.inr (Or.inl rfl),v,reach i i v h,e⟩
    exact Or.inl (reach i j z h)
  intro i j _
  obtain ⟨v,h,e⟩ := (ha (i,j)).1.2
  exact ⟨v,t j,Or.inr (Or.inr ⟨j,h⟩),Or.inr (Or.inl rfl),e⟩

end SparseFO
