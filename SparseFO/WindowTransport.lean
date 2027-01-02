module
public import SparseFO.PrefixBounds

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {P X Y V : Type}

def pushModel (e : X ≃ Y) (D : StructureOn L X) : StructureOn L Y :=
  fun k r w => D k r (e.symm ∘ w)

def pushMarks (e : X ≃ Y) (M : P → Finset X) : P → Finset Y :=
  fun j => (M j).map e.toEmbedding

theorem push_truth (e : X ≃ Y) (D : StructureOn L X)
    (f : RealFO L P V) (M : P → Finset X) (v : V → X) :
    RealSat (pushModel e D) f (pushMarks e M) (e ∘ v) ↔ RealSat D f M v := by
  induction f with
  | eq => exact e.injective.eq_iff
  | atom r u =>
    have a : e.symm ∘ (e ∘ v ∘ u) = v ∘ u := funext fun _ => e.symm_apply_apply _
    exact iff_of_eq (congrArg (D _ r) a)
  | mark => simp [RealSat,pushMarks]
  | neg _ ih => exact not_congr (ih M v)
  | conj _ _ ih jh => exact and_congr (ih M v) (jh M v)
  | allOf f ih => exact forall_congr' fun i => ih i M v
  | subst g u _ ih => exact ih (M ∘ g) (v ∘ u)
  | @ex _ _ I _ f ih =>
    have t (x : I → X) : Sum.elim (e ∘ x) (e ∘ v) = e ∘ Sum.elim x v := by
      funext i; cases i <;> rfl
    rw [RealSat,RealSat]
    constructor
    · rintro ⟨a,h⟩
      have u : e ∘ (e.symm ∘ a) = a := funext fun _ => e.apply_symm_apply _
      rw [← u,t] at h
      exact ⟨_,(ih _ _).mp h⟩
    rintro ⟨a,h⟩
    exact ⟨e ∘ a,by rw [t]; exact (ih _ _).mpr h⟩

theorem push_empty (e : X ≃ Y) (D : StructureOn L X)
    (f : RealFO L P Empty) (M : P → Finset X) :
    RealSat (pushModel e D) f (pushMarks e M) Empty.elim ↔ RealSat D f M Empty.elim := by
  simpa only [show e ∘ (Empty.elim : Empty → X) = Empty.elim from
    funext fun i => i.elim] using push_truth e D f M Empty.elim

theorem push_piece {K : Structures L} (e : X ≃ Y) (D : StructureOn L X)
    (m : PiecesOf K X D) : PiecesOf K Y (pushModel e D) := by
  obtain ⟨Z,F,p,a,b⟩ := m
  exact ⟨Z,F,e.symm.toEmbedding.trans p,a,fun _ _ v => b _ _ (e.symm ∘ v)⟩

end
end SparseFO
