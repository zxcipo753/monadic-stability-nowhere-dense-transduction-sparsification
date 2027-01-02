module
public import SparseFO.Frames

@[expose] public section
open Function
open scoped Classical
namespace SparseFO

variable {U B N X I : Type} {H : Facts U B N X} {M O : Set X}
  [DecidableEq I] {F : VisibleTable H I} {x : I → X} {b r : Prop}
  (A : Frame F M x b) (D : Frame F O x r) {c e : Bool}

theorem companion_indices (c : Bool) : c ≠ !c := by cases c <;> decide

theorem covers_axes (c : Bool) (i : I) (u : i ≠ A.role c) (v : i ≠ A.role (!c)) :
    x i ∈ M := by
  apply A.fixed
  rintro ⟨a,t⟩
  by_cases h : a = c
  · exact u (t.symm.trans (congrArg _ h))
  exact v (t.symm.trans (congrArg _ (show a = !c by cases a <;> cases c <;> simp_all)))

theorem off_axis (c : Bool) (i : I) (ne : i ≠ A.role c) :
    x i ∉ (A.line c).part 0 := by
  by_cases g : i = A.role (!c)
  · rw [g,← A.start]
    exact components_apart _ _ (A.apart c _ (companion_indices c)) 0 0 ((A.line _).inside 0)
  exact fun h => ((A.line c).piece 0).away h (covers_axes A c i ne g)

theorem frame_cross [Finite I] (ne : A.role c ≠ D.role e)
    (diff : ¬ (b ↔ r)) :
    let v := F.bit (update (update x (D.role e) (D.prof e)) (A.role c) (A.prof c))
    ((v ↔ b) → D.prof e ∈ (A.line c).part 0) ∧
    ((v ↔ r) → A.prof c ∈ (D.line e).part 0) := by
  dsimp only
  constructor
  · intro val
    by_contra no
    have h := visible_replacement (A.follows c) (update x (D.role e) (D.prof e))
      ⟨_,ne.symm,by simpa using D.mark e⟩ (by
        intro j u
        by_cases g : j = D.role e
        · simpa [g] using no
        simpa [g] using off_axis A c j u)
    rw [A.start,update_comm ne.symm,update_eq_self] at h
    exact diff (val.symm.trans (h.symm.trans (D.single e)))
  intro val
  by_contra no
  have h := visible_replacement (D.follows e) (update x (A.role c) (A.prof c))
    ⟨_,ne,by simpa using A.mark c⟩ (by
      intro j u
      by_cases g : j = A.role c
      · simpa [g] using no
      simpa [g] using off_axis D e j u)
  rw [D.start,update_comm ne,update_eq_self] at h
  rw [update_comm ne.symm] at val
  exact diff ((A.single c).symm.trans (h.trans val))

def Corner (F : VisibleTable H I) (x : I → X) (i h j : I) (u v w : X) :=
  F.bit (update (update (update x j w) h v) i u)

variable {i h j : I}

theorem corner_motion {g} (ag : Auto H g)
    (fix : ∀ z, z ≠ i → z ≠ h → z ≠ j → g (x z) = x z) (u v w : X) :
    Corner F x i h j (g u) (g v) (g w) ↔ Corner F x i h j u v w := by
  have eq : g ∘ update (update (update x j w) h v) i u =
      update (update (update x j (g w)) h (g v)) i (g u) := by
    rw [read_change,read_change,read_change]
    funext z
    by_cases a : z = i
    · simp [a]
    by_cases t : z = h
    · subst z; simp [a]
    by_cases d : z = j
    · subst z; simp [a,t]
    simp [a,t,d,fix _ a t d]
  unfold Corner
  rw [← eq]
  exact bit_motion F ag _

theorem corner_first {u v : X} (hj : h ≠ j) :
    Corner F x i h j u (x h) v ↔ F.bit (update (update x j v) i u) := by
  unfold Corner
  rw [update_comm hj.symm,update_eq_self]

theorem corner_middle {u v w : X} (ne : i ≠ h) :
    Corner F x i h j u v w ↔ F.bit (update (update (update x j w) i u) h v) := by
  unfold Corner
  rw [update_comm ne.symm]

theorem corner_last {u v w : X} (nj : i ≠ j) (hj : h ≠ j) :
    Corner F x i h j u v w ↔ F.bit (update (update (update x h v) i u) j w) := by
  unfold Corner
  rw [update_comm hj.symm,update_comm nj.symm]

theorem build_third (ex : D.role e ∉ Set.range A.role) :
    ThirdTest (A.line c) (A.line (!c)) (D.line e) (A.prof c) (A.prof (!c)) (D.prof e)
      (Corner F x (A.role c) (A.role (!c)) (D.role e)) := by
  have ne := A.inj.ne (companion_indices c)
  have nj : A.role c ≠ D.role e := fun h => ex ⟨c,h⟩
  have hj : A.role (!c) ≠ D.role e := fun h => ex ⟨!c,h⟩
  refine ⟨A.home c,A.home _,A.apart _ _ (companion_indices c) 0 0,?_,?_,?_,?_,?_⟩
  · exact fun _ a f => corner_motion a (fun z u v _ => f _ (covers_axes A c z u v))
  · intro g ag _
    exact A.follows c _ ⟨_,ne.symm,by simpa using A.mark (!c)⟩
  · exact A.follows c _ ⟨_,nj.symm,by simpa [hj.symm] using D.mark e⟩
  · intro u _
    simp only [corner_middle ne]
    exact A.follows (!c) _ ⟨_,hj.symm,by simpa [nj.symm] using D.mark e⟩
  · intro g ag
    simp only [corner_last nj hj]
    exact tracks_translated (D.follows e) _
      ⟨_,hj,by simpa [ne.symm] using A.mark (!c)⟩ ag

theorem forced_link (left : A.role c ∉ Set.range D.role)
    (right : D.role e ∉ Set.range A.role) (opposite : ¬ (b ↔ r)) :
    Linked H M O ((A.line c).part 0) ((D.line e).part 0) := by
  have a : A.role c ≠ D.role e := fun g => right ⟨_,g⟩
  have u : A.role (!c) ≠ D.role e := fun g => right ⟨_,g⟩
  have v : D.role (!e) ≠ A.role c := fun g => left ⟨_,g⟩
  refine exclusive_link (build_third A D (c := c) right) (build_third D A (c := e) left)
    (by rw [A.start]; exact D.fixed _ left) (by rw [D.start]; exact A.fixed _ right) ?_ ?_
  · rw [A.start,D.start,corner_first u,corner_first v,update_comm a.symm]
  rw [A.start,A.start,D.start,D.start,corner_first u,corner_first v,
    update_comm a.symm,update_eq_self,update_comm a,update_eq_self]
  exact fun g => opposite ((A.single c).symm.trans (g.symm.trans (D.single e)))

end SparseFO
