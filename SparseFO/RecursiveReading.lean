module
public import SparseFO.PairReturn
public import SparseFO.JointCalls

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} {A : Bare L Unit → Prop} {X I J : Type}
  {D : StructureOn L X} {R T : Signal L I}
variable [Fintype I] [DecidableEq I] {k l : ℕ} {u q : I → Bare L Unit} {r : Bare L I}
  {g : I → Bare L (Fin k ⊕ Unit)} {d : I → ℕ}

theorem return_exceptions (prev : Shorter K A (Fintype.card I)) (form : SortFormation K A)
    (tags : ∀ i, A (u i)) (typed : ∀ X D, K X D → GuardedOn D u r)
    (e : Finset (ExceptionCode K I)) (p : Bare L I) (hp : Readable K A (Field p))
    (ok : ∀ X D, K X D → ∀ x, InRoles D u x → (∀ j ∈ e, ¬ Exceptional D x j) →
      (Interp D r x ↔ Interp D p x)) : Readable K A (Field r) := by
  have other : Readable K A (fun _ D x => ∀ j : ↥e, ¬ Exceptional D x j.val) :=
    read_all (F := fun (j : ↥e) _ D x => ¬ Exceptional D x j.val) fun j => read_not (read_exception j.val)
  have pos : Readable K A (fun _ D x => ∃ j : ↥e, Exceptional D x j.val ∧ Interp D r x) :=
    read_any (F := fun (j : ↥e) _ D x => Exceptional D x j.val ∧ Interp D r x)
      fun j => read_restriction j.val prev form tags typed
  apply read_congr (read_or (read_and (read_roles u) (read_and other hp)) pos)
  intro X D m v
  constructor
  · rintro (⟨a,b,c⟩ | ⟨_,_,t⟩)
    · exact (ok X D m v a (fun j h => b ⟨j,h⟩)).mpr c
    exact t
  intro hit
  by_cases t : ∃ j : ↥e, Exceptional D v j.val
  · obtain ⟨j,h⟩ := t
    exact Or.inr ⟨j,h,hit⟩
  have a := typed X D m v hit
  exact Or.inl ⟨a,not_exists.mp t,(ok X D m v a (fun j h => not_exists.mp t ⟨j,h⟩)).mp hit⟩

def SmallerRanks (K : Structures L) (A : Bare L Unit → Prop) (I : Type) [Fintype I] [DecidableEq I]
    (n : ℕ) :=
  ∀ (v : I → Bare L Unit) (p : Bare L I) (c : I → ℕ), (∑ i, c i) < n →
    (∀ i, A (v i)) → (∀ X D, K X D → GuardedOn D v p) →
    (∀ X D, K X D → TypedRank D v p c) → Readable K A (Field p)

variable [∀ n, Countable (L n)] (low : SingletonBounds K) (closed : LimitClosed K)
    (form : SortFormation K A)

include low closed form

theorem positive_ranks [Nontrivial I] (prev : Shorter K A (Fintype.card I))
    (step : SmallerRanks K A I (∑ i, d i))
    (tags : ∀ i, A (u i)) (typed : ∀ X D, K X D → GuardedOn D u r)
    (bound : ∀ X D, K X D → TypedRank D u r d)
    (sep : ∀ X D, K X D → DistinctRows D u r)
    (pos : ∀ i, 1 ≤ d i) : Readable K A (Field r) := by
  obtain ⟨l,lp,height⟩ := all_role_heights low r
  obtain ⟨k,_,big,sz,room⟩ := promotion_budget d l
  obtain ⟨q,g,aux,img⟩ := form_profiles form tags r sz
  have calls (s : Finset I) (active : s.Nonempty) : Readable K A (Field (PromotedCall r g s)) := by
    refine step (NextRoles u q s) _ _ (total_drop d pos s active) ?_
      (fun X D m => call_guarded (img X D m) (typed X D m) s)
      (fun X D m => call_rank (img X D m) (sep X D m) lp big (bound X D m) pos room s)
    intro i
    unfold NextRoles
    split
    · exact aux _
    exact tags _
  obtain ⟨e,p,h,good⟩ := joint_calls low closed img tags aux typed big height calls
  exact return_exceptions prev form tags typed e p h good

theorem ranked_reading [Nontrivial I] (prev : Shorter K A (Fintype.card I))
    (tags : ∀ i, A (u i)) (typed : ∀ X D, K X D → GuardedOn D u r)
    (bound : ∀ X D, K X D → TypedRank D u r d) : Readable K A (Field r) := by
  generalize he : (∑ i, d i) = n
  induction n using Nat.strong_induction_on generalizing u r d with
  | h n ih =>
    subst n
    by_cases pos : ∀ i, 1 ≤ d i
    · have recurs : SmallerRanks K A I (∑ i, d i) :=
        fun _ _ _ lt ta ty b => ih _ lt ta ty b rfl
      obtain ⟨q,b,t,a⟩ := form_rows form tags r
      apply rows_return t a typed
      exact positive_ranks low closed form prev recurs t (fun X D m => row_call_guard (a X D m))
        (fun X D m => row_call_low (a X D m) (bound X D m))
        (fun X D m => row_call_distinct (a X D m) (typed X D m)) pos
    obtain ⟨i,h⟩ := not_forall.mp pos
    exact omit_position prev tags typed bound (i := i) (by omega)

omit [Fintype I] [DecidableEq I] in
theorem arity_reading (n : ℕ) : Shorter K A n := by
  induction n with
  | zero => exact fun _ _ _ lt => (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    intro J _ ne sz v p tags typed
    let _ : DecidableEq J := Classical.typeDecidableEq J
    rcases subsingleton_or_nontrivial J with one|two
    · exact single_position p
    have prev : Shorter K A (Fintype.card J) := by
      intro B _ m lt
      exact ih B m (by omega)
    obtain ⟨c,b⟩ := all_role_ranks low v p
    exact ranked_reading low closed form prev tags typed b

omit [DecidableEq I] in
/-- A single finite visible language and one reader, uniform over the
whole class and correct on repeated arguments as well. The class supplies
the ambient FO realization of the two allowed sort operations. -/
theorem recursive_reading [Nonempty I] (u : I → Bare L Unit) (r : Bare L I)
    (tags : ∀ i, A (u i)) :
    ∃ s : Panel K A, (∀ i, (⟨u i,tags i⟩ : Subtype A) ∈ s.1) ∧
      ∃ p : PanelText s (Fintype.card I), ∀ X D, K X D →
        NoBicliques (Records (PanelBook s) D) ∧
        ∀ v, InRoles D u v →
          (AtPanel s D p (v ∘ (Fintype.equivFin I).symm) ↔ Interp D r v) := by
  let a : Bare L I := .conj (.allOf fun i => .subst id (fun _ => i) (u i)) r
  have guard (X) (D : StructureOn L X) (_ : K X D) : GuardedOn D u a := fun _ t => t.1
  have read := arity_reading low closed form (Fintype.card I + 1) I inferInstance
    (Nat.lt_succ_self _) u a tags guard
  have cover (i : I) : ∀ᶠ s : Panel K A in atTop, (⟨u i,tags i⟩ : Subtype A) ∈ s.1 :=
    (eventually_ge_atTop (({⟨u i,tags i⟩},∅,∅) : Panel K A)).mono fun _ h => h.1 (mem_singleton_self _)
  obtain ⟨s,t,c⟩ := (read.and (eventually_all.mpr cover)).exists
  obtain ⟨p,h⟩ := t _ (Fintype.equivFin I)
  refine ⟨s,c,p,fun X D m => ⟨panel_sparse s m,fun v hv => ?_⟩⟩
  rw [h _ _ m,show (v ∘ (Fintype.equivFin I).symm) ∘ Fintype.equivFin I = v by funext j; simp]
  exact ⟨fun f => f.2,fun f => ⟨hv,f⟩⟩

end
end SparseFO
