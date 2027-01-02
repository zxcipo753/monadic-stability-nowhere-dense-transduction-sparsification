module
public import SparseFO.Corners

@[expose] public section
open Function
open scoped Classical
namespace SparseFO

variable {U B N X Y I : Type} {H : Facts U B N X} {M O : Set X} [DecidableEq I]
  {F : VisibleTable H I} {x : I → X} {b r : Prop}

/-- Orient the answers relative to the first bit, leaving all profile
maps and tags unchanged. -/
def Differs (b t : Prop) := ¬ (t ↔ b)

theorem change_event {C : Copies H M} {p : X} {T : X → Prop} (b : Prop)
    (h : EventualAnswer C p T) : EventualAnswer C p (fun z => Differs b (T z)) := by
  obtain ⟨n,t⟩ := h
  exact ⟨n,fun i hi => not_congr (iff_congr (t i hi) Iff.rfl)⟩

def TableBound (F : VisibleTable H I) :=
  ∀ (i : I) (b : Prop), ∃ n, ¬ Ladder (fun w y => Differs b (F.bit (update y i w))) n

theorem table_bound {L : ℕ → Type} {K : Structures L} {D : StructureOn L Y} {Z : Set Y}
    [Finite I] (low : SingletonBounds K) (mem : K Y D)
    (C : Chart D Z X) (fo : ReadsOne (TupleChart (fun _ : I => C)) F.bit) : TableBound F := by
  intro i b
  let E := TupleChart (fun _ : I => C)
  let f (a : E.slot) : C.slot ⊕ E.slot := if a.1 = i then .inl a.2 else .inr a
  have h : ReadsTwo C E (fun w y => Differs b (F.bit (update y i w))) := by
    apply over_congr (over_not (over_iff_const (over_pre fo f) b))
    intro a
    have eq : E.read (a ∘ f) = update (E.read (a ∘ Sum.inr)) i (C.read (a ∘ Sum.inl)) := by
      funext j
      by_cases e : j = i
      · subst j
        rw [update_self]
        apply congrArg C.read
        funext t
        change a (f ⟨i,t⟩) = a (.inl t)
        simp [f]
      rw [update_of_ne e]
      apply congrArg C.read
      funext t
      change a (f ⟨j,t⟩) = a (.inr ⟨j,t⟩)
      simp [f,e]
    change ¬ (F.bit (E.read (a ∘ f)) ↔ b) ↔ _
    rw [eq]
    exact Iff.rfl
  obtain ⟨n,ban⟩ := real_low low mem h
  refine ⟨n,?_⟩
  rintro ⟨u,v,hv⟩
  choose a ha using fun j => C.onto (u j)
  choose d hd using fun j => E.onto (v j)
  exact ban ⟨a,d,fun j k => by dsimp only; rw [ha,hd]; exact hv j k⟩

theorem table_rank {Z : Type} (bd : TableBound F) (i : I) (b : Prop) (f : Z → I → X) :
    FiniteRank (fun w z => Differs b (F.bit (update (f z) i w))) := by
  obtain ⟨n,h⟩ := bd i b
  obtain ⟨d,t⟩ := rank_from_ladders n
  exact ⟨d,t _ _ _ (fun ⟨a,v,e⟩ => h ⟨a,f ∘ v,e⟩)⟩

variable (A : Frame F M x b) (D : Frame F O x r) {c e : Bool}

theorem coincident_clash (nd : SparseHost H) (bd : TableBound F)
    (opp : ¬ (b ↔ r)) (first : A.role c = D.role e)
    (second : A.role (!c) = D.role (!e))
    (cross : F.bit (update (update x (A.role c) (A.prof c)) (D.role (!e)) (D.prof (!e))) ↔ b) :
    False := by
  let i := A.role c
  let j := A.role (!c)
  have ne : i ≠ j := A.inj.ne (companion_indices _)
  let T (u v : X) := Differs b (F.bit (update (update x i u) j v))
  have same : (A.line c).pt 0 = (D.line e).pt 0 := by rw [A.start,D.start,first]
  have also : (A.line (!c)).pt 0 = (D.line (!e)).pt 0 := by rw [A.start,D.start,second]
  have left (g) (ag : Auto H g) : EventualAnswer (A.line c) (A.prof c)
      (fun z => T z (g (D.prof (!e)))) := by
    unfold T
    simp only [update_comm ne]
    apply change_event
    exact A.follows c _ ⟨j,ne.symm,by
      have h : Marked F j (D.prof (!e)) := by rw [show j = _ from second]; exact D.mark _
      simpa using (mark_motion ag).mpr h⟩
  have right (v : X) (h : Marked F j v) :
      EventualAnswer (D.line e) (D.prof e) (fun z => T z v) := by
    unfold T
    simp only [update_comm ne]
    apply change_event
    have eq : D.role e = i := first.symm
    have law := D.follows e
    rw [eq] at law
    exact law _ ⟨j,ne.symm,by simpa using h⟩
  have fourth (u : X) (h : Marked F i u) :
      EventualAnswer (D.line (!e)) (D.prof (!e)) (T u) := by
    apply change_event
    have eq : D.role (!e) = j := second.symm
    have law := D.follows (!e)
    rw [eq] at law
    exact law _ ⟨i,ne,by simpa using h⟩
  have ri : Marked F i (D.prof e) := by rw [show i = _ from first]; exact D.mark _
  have rj : Marked F j (D.prof (!e)) := by rw [show j = _ from second]; exact D.mark _
  refine same_pair nd _ _ _ _ same also (A.apart _ _ (companion_indices _))
    (D.apart _ _ (companion_indices _)) _ (A.prof (!c)) _ (D.prof (!e)) (A.home c)
    (A.home _) (D.home e) T ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ left
    (fun g ag => right _ ((mark_motion ag).mpr rj)) (right _ (A.mark _)) ?_
    (fun g ag => fourth _ ((mark_motion ag).mpr (A.mark _)))
    (fun g ag => fourth _ ((mark_motion ag).mpr ri))
  · intro g ag u v
    apply not_congr
    apply iff_congr _ Iff.rfl
    have eq : g ∘ update (update x i u) j v = update (update x i (g u)) j (g v) := by
      rw [read_change,read_change]
      funext z
      by_cases a : z = j
      · simp [a]
      by_cases t : z = i
      · subst z; simp [ne]
      have h := ag.2 (x z) ⟨covers_axes A c z t a,covers_axes D e z
        (by rwa [← first]) (by rwa [← second])⟩
      simp [a,t,h]
    rw [← eq]
    exact bit_motion _ ag.1 _
  · exact table_rank bd j b (fun u => update x i u)
  · unfold T Differs i j
    rw [A.start,update_comm ne,update_eq_self]
    exact not_not.mpr (A.single _)
  · unfold T Differs i j
    rw [A.start,update_eq_self]
    exact not_not.mpr (A.single _)
  · unfold T Differs i j
    rw [D.start,first,second,update_comm (D.inj.ne (companion_indices e)),update_eq_self]
    exact fun h => opp (h.symm.trans (D.single _))
  · unfold T Differs i j
    rw [D.start,first,second,update_eq_self]
    exact fun h => opp (h.symm.trans (D.single _))
  · unfold T Differs i j
    rw [first,second]
    exact fun h => opp (h.symm.trans (D.pair _ _ (companion_indices _)))
  · unfold T Differs j
    rw [second]
    exact not_not.mpr cross
  · apply change_event
    exact A.follows (!c) _ ⟨i,ne,by simpa using ri⟩

end SparseFO
