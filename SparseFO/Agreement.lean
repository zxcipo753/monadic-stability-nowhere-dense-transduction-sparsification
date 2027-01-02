module
public import SparseFO.Oriented

@[expose] public section
open Function
open scoped Classical
namespace SparseFO

variable {U B N X I : Type} {H : Facts U B N X} {M O : Set X} [DecidableEq I]
  {F : VisibleTable H I} {x : I → X} {b r : Prop}
  (A : Frame F M x b) (D : Frame F O x r) {c e : Bool}

theorem overlap_clash [Finite I] (nd : SparseHost H) (bd : TableBound F)
    (opp : ¬ (b ↔ r)) (left : A.role c ∉ Set.range D.role)
    (right : D.role e ∉ Set.range A.role) (shared : A.role (!c) = D.role (!e))
    (cross : F.bit (update (update x (D.role e) (D.prof e)) (A.role c) (A.prof c)) ↔ b) :
    False := by
  let i := A.role c
  let j := D.role e
  let h := A.role (!c)
  have n : i ≠ j := fun g => right ⟨_,g⟩
  have a : i ≠ h := A.inj.ne (companion_indices _)
  have d : j ≠ h := fun g => right ⟨_,g.symm⟩
  let T (u v w : X) := Differs b (Corner F x i j h u v w)
  have link := forced_link A D left right opp
  have inC := (frame_cross A D n opp).1 cross
  have anchor (m) : (A.line (!c)).pt 0 ∉ (D.line e).part m := by
    rw [A.start,shared,← D.start]
    exact components_apart _ _ (D.apart _ _ (companion_indices _)) m 0 ((D.line _).inside 0)
  refine one_overlap nd _ _ _ link (A.apart _ _ (companion_indices _)) anchor
    (by rw [A.start]; exact D.fixed _ left) (by rw [D.start]; exact A.fixed _ right)
    (A.prof c) (D.prof e) (A.prof (!c)) T ?_ ?_ inC ?_ ?_ ?_ ?_ ?_ ?_
  · intro g ag u v w
    apply not_congr
    apply iff_congr _ Iff.rfl
    exact corner_motion ag.1 (fun z f t q => ag.2 _ ⟨covers_axes A c z f q,
      covers_axes D e z t (by rwa [← shared])⟩) u v w
  · unfold T Corner
    simp only [update_comm d.symm,update_comm a.symm]
    exact table_rank bd h b (fun z : X × X => update (update x j z.2) i z.1)
  · unfold T Differs Corner i j h
    rw [D.start,update_comm d.symm,update_eq_self]
    exact not_not.mpr (A.pair _ _ (companion_indices _).symm)
  · unfold T Differs Corner i j h
    rw [A.start,A.start,update_eq_self,update_comm n.symm,update_eq_self]
    exact fun t => opp (t.symm.trans (D.single e))
  · intro g ag
    unfold T
    simp only [corner_last a d]
    apply change_event
    exact tracks_translated (A.follows (!c)) _ ⟨i,a,by simpa [i] using A.mark c⟩ ag
  · intro g ag
    unfold T
    simp only [corner_last a d]
    apply change_event
    exact tracks_translated (A.follows (!c)) _ ⟨j,d,by simpa [n.symm] using D.mark e⟩ ag
  · intro g ag
    apply change_event
    exact A.follows c _ ⟨h,a.symm,by
      have mh : Marked F h (g (A.prof (!c))) := (mark_motion ag).mpr (A.mark _)
      simpa [d.symm] using mh⟩
  intro g ag
  unfold T
  simp only [corner_middle n]
  apply change_event
  exact D.follows e _ ⟨h,d.symm,by
    have mh : Marked F h (g (A.prof (!c))) := (mark_motion ag).mpr (A.mark _)
    simpa [a.symm] using mh⟩

theorem both_shared (nd : SparseHost H) (bd : TableBound F) (opp : ¬ (b ↔ r))
    (first : A.role c = D.role e) (second : A.role (!c) = D.role (!e)) : False := by
  by_cases cross : F.bit (update (update x (A.role c) (A.prof c))
      (D.role (!e)) (D.prof (!e))) ↔ b
  · exact coincident_clash A D nd bd opp first second cross
  have ne : A.role c ≠ D.role (!e) := first.symm ▸ D.inj.ne (companion_indices e)
  apply coincident_clash D A nd bd (fun h => opp h.symm) second.symm
  · simp only [Bool.not_not,first]
  simp only [Bool.not_not]
  rw [update_comm ne.symm]
  tauto

theorem one_shared [Finite I] (nd : SparseHost H) (bd : TableBound F) (opp : ¬ (b ↔ r))
    (shared : A.role (!c) = D.role (!e)) (ne : A.role c ≠ D.role e) : False := by
  have left : A.role c ∉ Set.range D.role := by
    rintro ⟨u,t⟩
    by_cases a : u = e
    · exact ne (t.symm.trans (congrArg _ a))
    have g : u = !e := by cases u <;> cases e <;> simp_all
    exact A.inj.ne (companion_indices c) (t.symm.trans ((congrArg _ g).trans shared.symm))
  have right : D.role e ∉ Set.range A.role := by
    rintro ⟨u,t⟩
    by_cases a : u = c
    · exact ne ((congrArg _ a.symm).trans t)
    have g : u = !c := by cases u <;> cases c <;> simp_all
    exact D.inj.ne (companion_indices e) (t.symm.trans ((congrArg _ g).trans shared))
  by_cases cross : F.bit (update (update x (D.role e) (D.prof e))
      (A.role c) (A.prof c)) ↔ b
  · exact overlap_clash A D nd bd opp left right shared cross
  apply overlap_clash D A nd bd (fun h => opp h.symm) right left shared.symm
  rw [update_comm ne]
  tauto

include A D in
theorem frame_agreement [Finite I] (nd : SparseHost H) (bd : TableBound F) : b ↔ r := by
  by_contra opp
  by_cases common : ∃ c e, A.role c = D.role e
  · obtain ⟨c,e,h⟩ := common
    by_cases u : A.role (!c) = D.role (!e)
    · exact both_shared A D nd bd opp h u
    exact one_shared A D nd bd opp (by simpa using h) u
  have left : A.role false ∉ Set.range D.role := fun ⟨e,t⟩ => common ⟨_,e,t.symm⟩
  have right (e) : D.role e ∉ Set.range A.role := fun ⟨c,t⟩ => common ⟨c,_,t⟩
  exact disjoint_pairs nd _ _ _ (D.apart false true Bool.false_ne_true 0 0)
    (forced_link A D left (right false) opp) (forced_link A D left (right true) opp)

variable {L T : ℕ → Type} {Y W : Type} {k l k' l' : ℕ} {P : Axes H M x} {Q : Axes H O x}

/-- On a common visible graph with the designated product streams,
the two unrestricted full evaluations agree. -/
theorem common_graph_agreement [Finite I] (nd : SparseHost H)
    (a : StreamReading F P b L Y k l) (d : StreamReading F Q r T W k' l')
    {J : ℕ → Type} {V : Type} {K : Structures J} {E : StructureOn J V} {Z : Set V}
    (low : SingletonBounds K) (mem : K V E)
    (C : Chart E Z X) (fo : ReadsOne (TupleChart (fun _ : I => C)) F.bit) : b ↔ r := by
  obtain ⟨u,_⟩ := read_frame a
  obtain ⟨v,_⟩ := read_frame d
  exact frame_agreement u v nd (table_bound low mem C fo)

end SparseFO
