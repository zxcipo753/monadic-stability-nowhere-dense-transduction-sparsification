module
public import SparseFO.FiniteTests

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {U B I X Y A : Type} {D : StructureOn L X} {E : StructureOn L Y}
  {o : Observation L T U B I} {K : Structures L}

def LimitClosed (K : Structures L) :=
  ∀ {A : Type} {W : A → Type} [∀ i, Nonempty (W i)] (F : ∀ i, StructureOn L (W i)),
    (∀ i, K _ (F i)) → ∀ u : Ultrafilter A, K _ (LimitModel F u)

theorem elementary_closed (S : Set (Bare L Empty)) :
    LimitClosed (fun _ D => ∀ p ∈ S, Interp D p Empty.elim) := by
  intro A W _ F h u p hp
  have eq : EmbedTuple (W := W) u (I := Empty) (fun _ => Empty.elim) = Empty.elim :=
    funext fun i => i.elim
  rw [← eq]
  exact (interp_limit u p _).mpr (Eventually.of_forall fun i => h i p hp)

theorem limit_enlargement (closed : LimitClosed K) (mem : K X D)
    (g : Enlargement D E) : K Y E := by
  induction g with
  | self => exact mem
  | @step V J F _ _ u ih => exact closed (W := fun _ : J => V) (fun _ => F) (fun _ => ih) u

structure Sample (o : Observation L T U B I) (K : Structures L) where
  space : Type
  full : StructureOn L space
  mem : K space full
  x : I → space
  role : OnRoles o full x

abbrev NumberedQuery (T : ℕ → Type) (I : Type) [Fintype I] := Numbered T (Fintype.card I)

def ReadTest [Fintype I] (s : Sample o K) (q : NumberedQuery T I) :=
  Expressed (ExpansionOf o s.full) (FinTest q) s.x

def AnswerAt (s : Sample o K) := Interp s.full o.relation s.x

def HitAt (s : Sample o K) (e : ExceptionCode K I) := Exceptional s.full s.x e

def AvoidAt (s : Sample o K) (t : Finset (ExceptionCode K I)) := ∀ e ∈ t, ¬ HitAt s e

theorem hit_limit {W : A → Type} [∀ i, Nonempty (W i)] (F : ∀ i, StructureOn L (W i))
    (u : Ultrafilter A) (x : ∀ i, I → W i) (e : ExceptionCode K I) :
    Exceptional (LimitModel F u) (EmbedTuple u x) e ↔
      Mean u (fun i => Exceptional (F i) (x i) e) := by
  let a := e.val.1
  let b := e.val.2.1
  have eq : EmbedTuple u (fun i => AtTwo (x i a) (x i b)) =
      AtTwo (EmbedTuple u x a) (EmbedTuple u x b) := by
    funext j; cases j <;> rfl
  have t := interp_limit (D := F) u (FinTest e.val.2.2) (fun i => AtTwo (x i a) (x i b))
  rw [eq] at t
  have emp {Z : Type} : (Empty.elim : Empty → Finset Z) = fun _ => ∅ := funext fun z => z.elim
  simpa only [Interp,emp,Exceptional,AtPair,a,b] using t

theorem sample_limit [Nonempty I] [Fintype I] (closed : LimitClosed K) (u : Ultrafilter A)
    (s : A → Sample o K) : ∃ m : Sample o K,
    (∀ e, HitAt m e ↔ Mean u (fun i => HitAt (s i) e)) ∧
    (∀ q, ReadTest m q ↔ Mean u (fun i => ReadTest (s i) q)) ∧
    (AnswerAt m ↔ Mean u (fun i => AnswerAt (s i))) := by
  let W := fun i => (s i).space
  let _ : ∀ i, Nonempty (W i) := fun i => ⟨(s i).x Classical.ofNonempty⟩
  let F := fun i => (s i).full
  let x := fun i => (s i).x
  have role : OnRoles o (LimitModel F u) (EmbedTuple u x) := fun j =>
    (interp_limit (D := F) u (o.role j) (fun i => Point (x i j))).mpr
      (Eventually.of_forall fun i => (s i).role j)
  exact ⟨⟨_,_,closed F (fun i => (s i).mem) u,_,role⟩,hit_limit F u x,
    fun q => interp_limit (D := F) u (Relative o.view (FinTest q)) x,
    interp_limit (D := F) u o.relation x⟩

end SparseFO
