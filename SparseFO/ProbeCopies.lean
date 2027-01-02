module
public import SparseFO.PinLearning

@[expose] public section
open Function Finset Encodable
namespace SparseFO
variable {n m k : ℕ} {P I A : Type} [Fintype I] [Fintype A] [Encodable I] [Encodable A]
    (f : P ≃ Fin k)
    (marks : (WindowLabels I A → Finset (Fin m)) → MarkInput n P)

def singleMark (z : WindowLabels I A × Fin m) (j : WindowLabels I A) :=
  if encode z.1 = encode j then ({z.2} : Finset (Fin m)) else ∅

omit [Fintype I] [Fintype A] in
theorem single_mark (z : WindowLabels I A × Fin m) (j : WindowLabels I A) (x : Fin m) :
    x ∈ singleMark z j ↔ z = (j,x) := by
  rcases z with ⟨i,y⟩
  simp only [singleMark,encode_injective.eq_iff,Prod.mk.injEq]
  by_cases h : i = j
  · simp [h,eq_comm]
  have t : encode i ≠ encode j := fun q => h (encode_injective q)
  simp [h,t]

def experiments :=
  (dictionary (WindowLabels I A × Fin m)).map fun z =>
    (endpoint z.1 z.2,storeMarks f (marks (singleMark z)))

def emptyExperiment := storeMarks f (marks (fun _ => ∅))

def learnedPin (j : P) (x : Fin n) :=
  (learnOp (f j).val x.val).eval (emptyExperiment f marks) (experiments f marks)

theorem sample_read (a : MarkInput n P) (j : P) (i : Fin n) :
    readStore (storeMarks f a) (f j).val i.val = a j i := by
  simp [storeMarks,readStore,rowRead]

theorem learned_pin (h : JustCopies marks) (j : P) (i : Fin n)
    {p : BitStore} {a : A → Finset (Fin m)} (u : SourceMarks p a) (l v : ℕ) :
    (learnedPin f marks j i).eval p l v = marks (windowMarks l v a) j i := by
  simp only [learnedPin,learnOp,LearnOp.eval,emptyExperiment,sample_read]
  rcases h j i with ⟨b,t⟩|⟨z,x,t⟩
  · cases b with
    | true => rw [t,t,ite_eq_left rfl]; rfl
    | false =>
      rw [t,t,ite_eq_right (by decide),seek_null]
      · rfl
      intro y hy
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hy
      exact (sample_read f _ _ _).trans (t _)
  have off : marks (fun _ => ∅) j i ≠ true := by simp [t]
  rw [ite_eq_right off,seek_source _ _ _ (endpoint z x)]
  · exact Bool.eq_iff_iff.mpr ((endpoint_bit u l v z x).trans (t _).symm)
  · intro y hy read
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hy
    dsimp only at read
    rw [sample_read,t,single_mark] at read
    subst w
    rfl
  refine ⟨_,List.mem_map.mpr ⟨(z,x),dictionary_full _,rfl⟩,?_⟩
  dsimp only
  rw [sample_read,t,single_mark]

theorem learned_copies (h : JustCopies marks)
    {p : BitStore} {a : A → Finset (Fin m)} (u : SourceMarks p a) (l v : ℕ) :
    paintProgram p l v (learnedCopies k n (emptyExperiment f marks) (experiments f marks)) =
      storeMarks f (marks (windowMarks l v a)) := by
  have t := learned_pin f marks h
  simp only [learnedPin] at t
  simp only [paintProgram,learnedCopies,storeMarks,List.map_map,comp_def]
  congr 1
  apply List.map_congr_left
  intro j _
  congr 1
  apply List.map_congr_left
  intro i _
  simpa only [Equiv.apply_symm_apply] using t (f.symm j) i u l v

theorem experiment_ticks :
    learningTicks k n (emptyExperiment f marks) (experiments f marks) ≤
      k*(1+n*(5*(Fintype.card (WindowLabels I A)*m)+8)) := by
  apply (learning_ticks _ _).trans
  simp only [experiments,dictionary,List.length_map,List.length_ofFn,Fintype.card_prod,Fintype.card_fin]
  exact le_rfl

end SparseFO
