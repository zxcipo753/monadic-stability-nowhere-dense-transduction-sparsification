module
public import SparseFO.WordHeight

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X C : Type} {k b d : ℕ}

abbrev IncTest (X : Type) (k : ℕ) := X → Fin k × X → Prop

def RespectsTwins (col : WordTwins d → C) (R : IncTest (WordTwins d) k) :=
  ∀ x y : WordTwins d, x.2 = y.2 → col x = col y →
    ∀ z : Fin k × WordTwins d, z.2 ≠ x → z.2 ≠ y → R x z → R y z

def AllLabels [Finite X] (R : IncTest X k) (x : X) : Finset (Fin k × X) :=
  let _ := Fintype.ofFinite X
  univ.filter (R x)

theorem all_labels [Finite X] (R : IncTest X k) (x : X) (z) :
    z ∈ AllLabels R x ↔ R x z := by
  simp [AllLabels]

/-- Keep all labels over a sample of b twins, with no attempt to
remove the ones based at a different member of that sample. -/
theorem sampled_degree {col : WordTwins d → C} {R : IncTest (WordTwins d) k}
    (sym : RespectsTwins col R) (sparse : ¬ RectangleOf R b)
    (v : Fin b → WordTwins d) (inj : Injective v)
    (base : ∀ i j, (v i).2 = (v j).2) (same : ∀ i j, col (v i) = col (v j)) (a : Fin b) :
    (AllLabels R (v a)).card ≤ k*b+b := by
  let S := AllLabels R (v a)
  let B := univ.image (fun t : Fin k × Fin b => (t.1,v t.2))
  have cost : B.card ≤ k*b := card_image_le.trans (by simp)
  suffices h : (S \ B).card < b by
    have sub : S ⊆ B ∪ (S \ B) := by
      intro x hx
      by_cases g : x ∈ B
      · exact mem_union_left _ g
      exact mem_union_right _ (mem_sdiff.mpr ⟨hx,g⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add cost h.le))
  by_contra! plenty
  let u := (Fintype.equivFin ↥(S \ B)).symm
  have le : b ≤ Fintype.card ↥(S \ B) := by simpa
  let z := fun i => u (Fin.castLE le i)
  refine sparse ⟨v,fun j => (z j).val,inj,?_,?_⟩
  · intro i j g
    have eq := u.injective (show z i = z j from Subtype.ext g)
    exact (Fin.castLEOrderEmb le).injective eq
  intro i j
  have hz := mem_sdiff.mp (z j).property
  have diff (t) : (z j).val.2 ≠ v t := by
    intro e
    exact hz.2 (mem_image.mpr ⟨((z j).val.1,t),mem_univ _,Prod.ext rfl e.symm⟩)
  exact sym _ _ (base a i) (same a i) _ (diff a) (diff i)
    ((all_labels _ _ _).mp hz.1)

theorem twin_sample [Fintype C] (col : WordTwins d → C)
    (many : Fintype.card C * b < d) :
    ∃ s : WordVertex d → Fin b → WordTwins d, ∀ x,
      Injective (s x) ∧ (∀ i, (s x i).2 = x) ∧ (∀ i j, col (s x i) = col (s x j)) := by
  suffices h : ∀ x : WordVertex d, ∃ v : Fin b → WordTwins d,
      Injective v ∧ (∀ i, (v i).2 = x) ∧ (∀ i j, col (v i) = col (v j)) by
    choose v hv using h
    exact ⟨v,hv⟩
  intro x
  obtain ⟨c,h⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun i => col (i,x))
    (show Fintype.card C * b < Fintype.card (Fin d) by simpa)
  let S := univ.filter fun i => col (i,x) = c
  have sub : b ≤ S.card := h.le
  let u := (Fin.castLEOrderEmb sub).trans (S.orderEmbOfFin rfl)
  have eq (i : Fin b) : col (u i,x) = c :=
    (mem_filter.mp (S.orderEmbOfFin_mem rfl (Fin.castLE sub i))).2
  exact ⟨fun i => (u i,x),fun _ _ e => u.injective (congrArg Prod.fst e),
    fun _ => rfl,fun i j => (eq i).trans (eq j).symm⟩

end
end SparseFO
