module
public import SparseFO.PrefixVisitBound

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {m n : ℕ} {K : Structures L} {X : Type}

/-- The first prefix has one element. Extend the suffix by one
predecessor at a time, so position zero always names the new element. -/
def beforeEnd (i : Fin m) : Fin (i.val+1) ↪ Fin m where
  toFun j := ⟨m-(i.val+1)+j.val,by omega⟩
  inj' := by intro j k h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

def denseCopy (D : StructureOn L (Fin m)) : InputFamily L m :=
  fun s => .dense fun i => decide (D s.1 s.2 ((lexSlots m s.1).symm i))

theorem dense_copy (D : StructureOn L (Fin m)) : inputFamily (denseCopy D) = D := by
  funext n r v
  simp [inputFamily,denseCopy,relationTruth]

def restrictionInput (R : InputFamily L m) (i : Fin m) :=
  denseCopy (L := L) (m := i.val+1) fun n r u =>
    inputFamily R n r (beforeEnd i ∘ u)

theorem restriction_input {R : InputFamily L m} (h : K _ (inputFamily R)) (i : Fin m) :
    PiecesOf K _ (inputFamily (restrictionInput R i)) := by
  rw [restrictionInput,dense_copy]
  exact ⟨_,_,beforeEnd i,h,fun _ _ _ => Iff.rfl⟩

def extensionData (R : InputFamily L m) (i : Fin m) :=
  pushModel (finSuccEquiv i.val) (inputFamily (restrictionInput R i))

theorem extension_data {R : InputFamily L m} (h : K _ (inputFamily R)) (i : Fin m) :
    PiecesOf K _ (extensionData R i) :=
  push_piece _ _ (restriction_input h _)

theorem preceding_input (R : InputFamily L m) (i j : Fin m) (h : i.val = j.val+1)
    (d : ℕ) (r : L d) (u : Fin d → Fin i.val) :
    prefixReduct (extensionData R i) d r u ↔
    inputFamily (restrictionInput R j) d r (fun k => Fin.cast h (u k)) := by
  simp only [prefixReduct,extensionData,pushModel,restrictionInput,dense_copy]
  apply iff_of_eq
  apply congrArg (inputFamily R d r)
  funext k
  apply Fin.ext
  simp [beforeEnd]
  omega

theorem final_input (R : InputFamily L (m+1)) :
    inputFamily (restrictionInput R (Fin.last m)) = inputFamily R := by
  rw [restrictionInput,dense_copy]
  funext d r u
  apply congrArg (inputFamily R d r)
  funext k
  exact Fin.ext (by simp [beforeEnd])

def indexedCopy [Finite X] (D : StructureOn L X) : InputFamily L (Nat.card X) :=
  denseCopy (pushModel (Finite.equivFin X) D)

theorem indexed_copy [Finite X] {D : StructureOn L X} (h : K X D) :
    PiecesOf K _ (inputFamily (indexedCopy D)) := by
  rw [indexedCopy,dense_copy]
  exact ⟨_,_,(Finite.equivFin X).symm.toEmbedding,h,fun _ _ _ => Iff.rfl⟩

end
end SparseFO
