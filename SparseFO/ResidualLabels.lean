module
public import SparseFO.TwinSampling

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X T : Type} {k r m : ℕ} {R : X → X → Prop}

theorem residual_rows (h : ¬ Ladder R 2) {x u y} (a : R x y) (b : R u y) :
    R x = R u := by
  have force (x u y z) (a : R x y) (b : R u y) (g : R x z) : R u z := by
    by_contra ne
    refine h ⟨![x,u],![z,y],?_⟩
    intro i j
    fin_cases i <;> fin_cases j
    · exact iff_of_true g (by decide)
    · exact iff_of_true a (by decide)
    · exact iff_of_false ne (by decide)
    exact iff_of_true b (by decide)
  exact funext fun _ => propext ⟨force _ _ _ _ a b,force _ _ _ _ b a⟩

def Residue [Finite X] (R : X → X → Prop) (y : X) : Finset (X → Prop) :=
  let _ := Fintype.ofFinite X
  (univ.filter fun x => R x y).image R

theorem residue_small [Finite X] (h : ¬ Ladder R 2) (y : X) : (Residue R y).card ≤ 1 := by
  let _ := Fintype.ofFinite X
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨x,g,rfl⟩ := mem_image.mp hu
  obtain ⟨z,t,rfl⟩ := mem_image.mp hv
  exact residual_rows h (mem_filter.mp g).2 (mem_filter.mp t).2

theorem residue_test [Finite X] (R : X → X → Prop) (x y) : R x ∈ Residue R y ↔ R x y := by
  let _ := Fintype.ofFinite X
  constructor
  · intro h
    obtain ⟨u,t,e⟩ := mem_image.mp h
    rw [← e]
    exact (mem_filter.mp t).2
  exact fun h => mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

def Collected (F : Fin r → Finset T) (B : Finset (X → Prop)) :=
  (univ.biUnion fun i => (F i).image (Prod.mk i)).disjSum B

theorem collected_card {F : Fin r → Finset T} {B : Finset (X → Prop)}
    (small : ∀ i, (F i).card ≤ m) (one : B.card ≤ 1) :
    (Collected F B).card ≤ r*m+1 := by
  unfold Collected
  rw [card_disjSum]
  apply Nat.add_le_add _ one
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun i (_ : i ∈ univ) => card_image_le.trans (small i))).trans (by simp)

theorem collected_tag (F : Fin r → Finset T) (B : Finset (X → Prop)) (i : Fin r) (z : T) :
    Sum.inl (i,z) ∈ Collected F B ↔ z ∈ F i := by
  simp [Collected]

def Predicts (I J : IncTest X k) (x y : X) := ∃ z, I x z ∧ J y z

def Rounds (R : X → X → Prop) (I J : Fin r → IncTest X k) (x y : X) : ℕ → Prop
  | 0 => R x y
  | t+1 => if e : t < r then ¬ (Rounds R I J x y t ↔ Predicts (I ⟨t,e⟩) (J ⟨t,e⟩) x y)
      else Rounds R I J x y t

theorem rounds_back (I J : Fin r → IncTest X k) {x y u v : X}
    (hits : ∀ t, Predicts (I t) (J t) x y ↔ Predicts (I t) (J t) u v)
    (s : ℕ) (e : Rounds R I J x y s ↔ Rounds R I J u v s) : R x y ↔ R u v := by
  induction s with
  | zero => exact e
  | succ t ih =>
    apply ih
    rw [Rounds,Rounds] at e
    split at e
    · rename_i h
      rw [hits ⟨t,h⟩] at e
      tauto
    exact e

end
end SparseFO
