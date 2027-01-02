module
public import SparseFO.ForestLimit

@[expose] public section
open Function Filter
open scoped Classical
namespace SparseFO

variable {A : Type} {X Y : A → Type} {U : Ultrafilter A} {c p n : ℕ}
  {E : ∀ i, Y i → Y i → Prop} {π : ∀ i, X i → Y i}

theorem common_tag (U : Ultrafilter A) (x : ∀ i, Fin c × X i) :
    ∃ t, Mean U fun i => (x i).1 = t :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun i => ⟨(x i).1,rfl⟩)

noncomputable def CopyPoint (U : Ultrafilter A) (x : ∀ i, Fin c × X i) : Fin c × Ultra U X :=
  ((common_tag U x).choose,LiftPoint U (fun i => (x i).2))

noncomputable def CopyMarks (U : Ultrafilter A) (M : ∀ i, Marks c p (X i)) :
    Marks c p (Ultra U X) := fun x b => decide (Mean U fun i => M i (x.1,x.2.out i) b = true)

noncomputable def CopyMap (U : Ultrafilter A) (π : ∀ i, X i → Y i) (x : Ultra U X) :=
  LiftPoint U fun i => π i (x.out i)

theorem map_point (U : Ultrafilter A) (π : ∀ i, X i → Y i) (x : ∀ i, X i) :
    CopyMap U π (LiftPoint U x) = LiftPoint U (fun i => π i (x i)) :=
  (lift_equal U _ _).mpr ((factors_agree U x).mono fun i e => congrArg (π i) e)

theorem copy_tag (U : Ultrafilter A) (x : ∀ i, Fin c × X i) :
    Mean U fun i => (x i).1 = (CopyPoint U x).1 := (common_tag U x).choose_spec

theorem copy_onto (U : Ultrafilter A) (v : Fin c × Ultra U X) :
    ∃ x, CopyPoint U x = v := by
  let x := fun i => (v.1,v.2.out i)
  obtain ⟨_,t⟩ := (copy_tag U x).exists
  exact ⟨x,Prod.ext t.symm (Quotient.out_eq _)⟩

noncomputable def CopyEnv (U : Ultrafilter A) (a : ∀ i, Fin n → Fin c × X i) :=
  fun j => CopyPoint U fun i => a i j

theorem copy_cons (U : Ultrafilter A) (a : ∀ i, Fin n → Fin c × X i) (x : ∀ i, Fin c × X i) :
    CopyEnv U (fun i => Fin.cons (x i) (a i)) = Fin.cons (CopyPoint U x) (CopyEnv U a) := by
  funext j; cases j using Fin.cases <;> rfl

theorem copy_truth [∀ i, Nonempty (X i)] [NeZero c] (U : Ultrafilter A) (E : ∀ i, Y i → Y i → Prop) (π : ∀ i, X i → Y i)
    (M : ∀ i, Marks c p (X i)) (f : FO 2 c p n) (a : ∀ i, Fin n → Fin c × X i) :
    Holds (BinaryGraph (Blown (Across U E) (CopyMap U π))) (CopyMarks U M) f (CopyEnv U a) ↔
    Mean U fun i => Holds (BinaryGraph (Blown (E i) (π i))) (M i) f (a i) := by
  induction f with
  | eq j k =>
    simp only [Holds,Prod.ext_iff,Mean,eventually_and]
    refine and_congr ?_ (lift_equal U _ _)
    apply (mean_const U _).symm.trans
    exact eventually_congr (((copy_tag U (fun i => a i j)).and
      (copy_tag U (fun i => a i k))).mono fun i h => by rw [h.1,h.2]; rfl)
  | origin => exact lift_equal U _ _
  | tag j t =>
    apply (mean_const U _).symm.trans
    exact eventually_congr ((copy_tag U (fun i => a i j)).mono fun i h => by simp only [Holds,h]; rfl)
  | mark j t =>
    simp only [Holds,CopyMarks,decide_eq_true_eq]
    exact eventually_congr (((copy_tag U (fun i => a i j)).and
      (factors_agree U (fun i => (a i j).2))).mono fun i h => by
        have eq : ((CopyEnv U a j).1,(CopyEnv U a j).2.out i) = a i j := Prod.ext h.1.symm h.2
        rw [eq])
  | atom v =>
    simp only [Holds,BinaryGraph,Blown,CopyEnv,CopyPoint,map_point,across_lift]
  | neg _ ih => exact (not_congr (ih a)).trans (mean_neg U _).symm
  | conj _ _ ih jh => simp only [Holds,ih,jh,Mean,eventually_and]
  | ex f ih =>
    simp only [Holds]
    constructor
    · rintro ⟨z,h⟩
      obtain ⟨x,rfl⟩ := copy_onto U z
      rw [← copy_cons] at h
      exact ((ih _).mp h).mono fun i g => ⟨_,g⟩
    intro h
    have pick (i) : ∃ x, (∃ y, Holds (BinaryGraph (Blown (E i) (π i))) (M i) f
        (Fin.cons y (a i))) → Holds (BinaryGraph (Blown (E i) (π i))) (M i) f (Fin.cons x (a i)) := by
      classical
      by_cases t : ∃ y, Holds (BinaryGraph (Blown (E i) (π i))) (M i) f (Fin.cons y (a i))
      · exact ⟨t.choose,fun _ => t.choose_spec⟩
      exact ⟨Classical.ofNonempty,fun e => (t e).elim⟩
    choose x hx using pick
    refine ⟨CopyPoint U x,?_⟩
    rw [← copy_cons]
    exact (ih _).mpr (h.mono hx)

end SparseFO
