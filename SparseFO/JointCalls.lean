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

def CallUnion (r : Bare L I) (q : I → Bare L Unit) (g : I → Bare L (Fin k ⊕ Unit)) :
    Signal L I := fun _ D x =>
  ∃ s : {s : Finset I // s.Nonempty}, (∀ i, i ∈ s.val ↔ InsideTag D (q i) (x i)) ∧
    Interp D (PromotedCall r g s.val) x

theorem read_calls (h : ∀ s : Finset I, s.Nonempty → Readable K A (Field (PromotedCall r g s))) :
    Readable K A (CallUnion r q g) := by
  unfold CallUnion
  apply read_any
  intro s
  refine read_and ?_ (h _ s.property)
  apply read_all
  intro i
  by_cases e : i ∈ s.val
  · exact read_congr (read_one (q i) i) (fun _ _ _ _ => by simp [e])
  exact read_congr (read_not (read_one (q i) i)) (fun _ _ _ _ => by simp [e])

theorem call_union (img : ProfileData D u q r g l) (big : 2*(l^2+l) < k)
    (x : I → X) (t : List I) (nd : t.Nodup) (ne : t ≠ [])
    (matchTag : ∀ i, i ∈ t ↔ InsideTag D (q i) (x i)) (p : I → Fin k → X)
    (names : ∀ i ∈ t, RuleGraph D (g i) (p i) (x i)) :
    CallUnion r q g X D x ↔ Eval (FlatMatrix D r) p t x := by
  have ev (s : Finset I) (a : ∀ i, i ∈ s ↔ InsideTag D (q i) (x i)) :
      Interp D (PromotedCall r g s) x ↔ Eval (FlatMatrix D r) p t x := by
    apply eval_call (p := p) img big
    · exact fun i hi => names i ((matchTag i).mpr ((a i).mp hi))
    exact (List.perm_ext_iff_of_nodup (nodup_toList s) nd).mpr (fun i => mem_toList.trans ((a i).trans (matchTag i).symm))
  have m : ∀ i, i ∈ t.toFinset ↔ InsideTag D (q i) (x i) :=
    fun i => List.mem_toFinset.trans (matchTag i)
  have e : t.toFinset.Nonempty := by
    obtain ⟨i,b⟩ := List.exists_mem_of_ne_nil t ne
    exact ⟨i,List.mem_toFinset.mpr b⟩
  exact ⟨fun ⟨s,a,h⟩ => (ev _ a).mp h,fun h => ⟨⟨_,e⟩,m,(ev _ m).mpr h⟩⟩

def CallRecord (s : Panel K A) (u : I → Bare L Unit) (r : Bare L I)
    (g : I → Bare L (Fin k ⊕ Unit)) (l : ℕ) (tags : I → Lamps s)
    (p : PanelText s (Fintype.card I)) : Observation L (PanelLang s) (Lamps s) (PanelLinks s) I :=
  ⟨PanelView s,(PanelBook s).un,(PanelBook s).bi,u,tags,r,_,(Fintype.equivFin I).symm,p,k,l,g⟩

omit [DecidableEq I] in
theorem record_bit (s : Panel K A) (u : I → Bare L Unit) (r : Bare L I)
    (g : I → Bare L (Fin k ⊕ Unit)) (l : ℕ) (tags : I → Lamps s)
    (p : PanelText s (Fintype.card I)) (D : StructureOn L X) (x : I → X) :
    OutputTest (CallRecord s u r g l tags p) D x ↔
      AtPanel s D p (x ∘ (Fintype.equivFin I).symm) := by
  let o := CallRecord s u r g l tags p
  have eq {n : ℕ} (a : PanelText s n) : VisibleTest o a = VisibleTest (PanelBook s) a := by
    induction a with
    | eq | unary | binary => rfl
    | bit z => exact z.elim
    | neg _ ih | ex _ ih => rw [VisibleTest,VisibleTest,ih]
    | conj _ _ ih jh => rw [VisibleTest,VisibleTest,ih,jh]
  unfold OutputTest
  rw [eq]
  rfl

theorem joint_calls (low : SingletonBounds K) (closed : LimitClosed K) [Nontrivial I]
    [∀ n, Countable (L n)] (img : ∀ X D, K X D → ProfileData D u q r g l)
    (tags : ∀ i, A (u i)) (aux : ∀ i, A (q i))
    (typed : ∀ X D, K X D → GuardedOn D u r) (big : 2*(l^2+l) < k)
    (height : ∀ X D, K X D → ∀ i, ¬ Ladder (fun w y => Interp D r (update y i w)) (l+1))
    (recurs : ∀ s : Finset I, s.Nonempty → Readable K A (Field (PromotedCall r g s))) :
    ∃ e : Finset (ExceptionCode K I), ∃ Q : Bare L I, Readable K A (Field Q) ∧
      ∀ X D, K X D → ∀ x, InRoles D u x → (∀ j ∈ e, ¬ Exceptional D x j) →
        (Interp D r x ↔ Interp D Q x) := by
  have avail (i : I) : ∀ᶠ s : Panel K A in atTop, ∃ j : Lamps s, LabelAt s.2.1 j = q i := by
    filter_upwards [eventually_ge_atTop ((∅,{q i},∅) : Panel K A)] with s hs
    exact label_at (hs.2.1 (mem_singleton_self _))
  obtain ⟨s,⟨⟨hs,t⟩,hu⟩,hq⟩ := ((((read_calls (q := q) recurs).and (eventually_all.mpr avail)).and
    (eventually_all.mpr (fun i => panel_covers (K := K) (tags i)))).and
    (eventually_all.mpr (fun i => panel_covers (K := K) (aux i)))).exists
  choose lamp names using t
  obtain ⟨p,hp⟩ := hs _ (Fintype.equivFin I)
  let o := CallRecord s u r g l lamp p
  have enc (X) (D : StructureOn L X) (m : K X D) : Encodes o D := by
    have a := img X D m
    have tag (i : I) (x : X) : OnTag o D i x ↔ InsideTag D (q i) x := by
      rw [← names i]
      exact Iff.rfl
    refine ⟨fun i y e => hu i X D y e, fun i y e f => (a i).fresh y e ((tag i y).mp f),
      typed X D m,panel_sparse s m,big,height X D m,?_,?_,?_,?_,?_⟩
    · intro i v z hit
      have b := ((a i).typed v z hit).2
      exact ⟨hq i X D z b,(tag i z).mpr b⟩
    · exact fun i v sub => (a i).total v.val ⟨sub,v.property⟩
    · exact fun i z _ hit => (a i).onto z ((tag _ _).mp hit)
    · exact fun i v z hit => ((a i).typed v z hit).1.2
    intro x _ w nd ne marks v pres
    refine (record_bit s u r g l lamp p D x).trans ((hp X D m _).trans ?_)
    change I → X at x
    rw [show (x ∘ (Fintype.equivFin I).symm) ∘ Fintype.equivFin I = x by
      funext j; simp]
    exact call_union a big x w nd ne (fun i => (marks i).trans (tag _ _)) v pres
  have ok (X) (D : StructureOn L X) (m : K X D) : Admissible o D :=
    ⟨real_theory low m,fun ext => enc _ _ (limit_enlargement closed m ext)⟩
  obtain ⟨e,t,b⟩ := finite_separation closed ok
  obtain ⟨Q,c⟩ := truth_table e t b
  exact ⟨e,_,panel_read s Q,fun X D m x h => c ⟨X,D,m,x,h⟩⟩

end
end SparseFO
