module
public import SparseFO.RadixCompare

@[expose] public section
open Function Finset Encodable
namespace SparseFO
variable {L : ℕ → Type} {I A : Type} [Fintype I] [Fintype A] [Encodable I] [Encodable A]
    {m : ℕ}

abbrev CutLabel (I A : Type) := Bool × (I ⊕ A)

/-- The tag bits are constant unary sets. Reading a tag therefore works
also when there are no slots on which to read a unary bit. -/
def cutSets (l : ℕ) : CutLabel I A → Finset (Fin m) :=
  if h : l < Fintype.card I * m^Fintype.card A then
    let r := radixOrder I A m ⟨l,h⟩
    fun
    | (false,.inl i) => if fintypeEquivFin i < fintypeEquivFin r.1 then univ else ∅
    | (true,.inl i) => if fintypeEquivFin i = fintypeEquivFin r.1 then univ else ∅
    | (false,.inr a) => univ.filter fun x => x < r.2 a
    | (true,.inr a) => {r.2 a}
  else fun _ => univ

def tagFlag (i : I) (b : Bool) : RealFO L (CutLabel I A) A :=
  .ex (I := Unit) (.mark (b,.inl i) (.inl ()))

def digitTest (j : Fin (Fintype.card A)) : RealFO L (CutLabel I A) A :=
  .conj (.mark (false,.inr (digitSlot A j)) (digitSlot A j))
    (.allOf fun k : {k // j < k} => .mark (true,.inr (digitSlot A k.val)) (digitSlot A k.val))

def cutTest (i : I) : RealFO L (CutLabel I A) A :=
  .neg (.conj (.neg (tagFlag i false))
    (.neg (.conj (tagFlag i true) (.neg (.allOf fun j => .neg (digitTest j))))))

variable (D : StructureOn L (Fin m)) (i : I) (v : A → Fin m)

omit [Fintype I] [Fintype A] [Encodable I] [Encodable A] in
theorem tag_flag (M : CutLabel I A → Finset (Fin m)) (b : Bool) :
    RealSat D (tagFlag i b) M v ↔ (M (b,.inl i)).Nonempty := by
  change (∃ u : Unit → Fin m, u () ∈ _) ↔ _
  exact ⟨fun ⟨_,t⟩ => ⟨_,t⟩,fun ⟨x,t⟩ => ⟨fun _ => x,t⟩⟩

theorem digit_test (l : ℕ) (h : l < Fintype.card I * m^Fintype.card A)
    (j : Fin (Fintype.card A)) :
    RealSat D (digitTest j) (cutSets (I := I) l) v ↔
      let w := (radixOrder I A m ⟨l,h⟩).2
      v (digitSlot A j) < w (digitSlot A j) ∧
        ∀ k, j < k → v (digitSlot A k) = w (digitSlot A k) := by
  simp [RealSat,digitTest,cutSets,h]

theorem cut_test (x : Fin m) (l : ℕ) :
    RealSat D (cutTest i) (cutSets l) v ↔ ((radixOrder I A m).symm (i,v)).val < l := by
  have nonempty : (univ : Finset (Fin m)).Nonempty := ⟨x,mem_univ _⟩
  change (¬ ((¬ RealSat D (tagFlag i false) (cutSets l) v) ∧
    ¬ (RealSat D (tagFlag i true) (cutSets l) v ∧ ¬ ∀ j,
      ¬ RealSat D (digitTest j) (cutSets (I := I) l) v))) ↔ _
  rw [tag_flag,tag_flag]
  by_cases h : l < Fintype.card I * m^Fintype.card A
  · let t := radixOrder I A m ⟨l,h⟩
    have r := rank_order i t.1 v t.2
    rw [Prod.mk.eta,show (radixOrder I A m).symm t = ⟨l,h⟩ from Equiv.symm_apply_apply _ _] at r
    refine Iff.trans ?_ r.symm
    simp only [digit_test D v l h]
    simp only [cutSets,dite_eq_left h,t,digitsBefore,Function.comp_apply]
    simp only [not_and_or,not_not,not_forall,Equiv.apply_eq_iff_eq]
    split <;> split <;> simp_all
  have b := ((radixOrder I A m).symm (i,v)).isLt
  have t : ((radixOrder I A m).symm (i,v)).val < l := by omega
  simp [cutSets,h,nonempty,t]

end SparseFO
