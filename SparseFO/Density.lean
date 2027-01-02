module
public import SparseFO.Colors

public section
open Finset
open scoped Classical
namespace SparseFO

variable {X Y T : Type} {m : ℕ}

def SquareFree (E : Finset (X × Y)) : Prop :=
  ∀ x u y v, (x,y) ∈ E → (x,v) ∈ E → (u,y) ∈ E → (u,v) ∈ E → x = u ∨ y = v

/-- Assign an edge to its row if it is the unique edge there, to its column otherwise. -/
theorem charge_edges (H : Finset (X × Y)) (A : Finset X) (B : Finset Y)
    (ends : ∀ e ∈ H, e.1 ∈ A ∧ e.2 ∈ B)
    (star : ∀ x u y v, (x,y) ∈ H → (x,v) ∈ H → (u,y) ∈ H → x = u ∨ y = v) :
    H.card ≤ A.card + B.card := by
  classical
  let one := fun x y => ∀ v, (x,v) ∈ H → y = v
  let f : X × Y → X ⊕ Y := fun e => if one e.1 e.2 then .inl e.1 else .inr e.2
  rw [← card_disjSum]
  apply card_le_card_of_injOn f
  · intro e he
    obtain ⟨ha,hb⟩ := ends e he
    change f e ∈ A.disjSum B
    unfold f
    split <;> simp [ha,hb]
  rintro ⟨x,y⟩ xy ⟨u,v⟩ uv eq
  change (if one x y then Sum.inl x else Sum.inr y) =
    (if one u v then Sum.inl u else Sum.inr v) at eq
  split at eq <;> split at eq
  · rename_i a _
    have e := Sum.inl.inj eq
    subst u
    exact Prod.ext rfl (a _ uv)
  · cases eq
  · cases eq
  · rename_i a _
    have e := Sum.inr.inj eq
    subst v
    have g : x = u := by
      by_contra ne
      exact a (fun w xw => (star x u y w xy xw uv).resolve_left ne)
    exact Prod.ext g rfl

def IntersectionCode [DecidableEq T] (E : Finset (X × Y))
    (L : X → Finset T) (R : Y → Finset T) :=
  ∀ x u y v, L x ∩ R y = L u ∩ R v → ((x,y) ∈ E ↔ (u,v) ∈ E)

theorem count_kept [Fintype X] [Fintype Y] [DecidableEq T]
    {E : Finset (X × Y)} (sq : SquareFree E)
    {L : X → Finset T} {R : Y → Finset T} (rep : IntersectionCode E L R) (c : T → Fin 3) :
    (E.filter fun e => Good c (L e.1) (R e.2)).card ≤
      (univ.filter fun x => Keep 0 c (L x)).card + (univ.filter fun y => Keep 1 c (R y)).card := by
  apply charge_edges
  · intro e he
    have g := (mem_filter.mp he).2
    exact ⟨mem_filter.mpr ⟨mem_univ _,g.1⟩,mem_filter.mpr ⟨mem_univ _,g.2.1⟩⟩
  intro x u y v a b d
  obtain ⟨xy,g⟩ := mem_filter.mp a
  obtain ⟨xv,h⟩ := mem_filter.mp b
  obtain ⟨uy,i⟩ := mem_filter.mp d
  have j : Good c (L u) (R v) :=
    ⟨i.1,h.2.1,i.2.2.trans (g.2.2.symm.trans h.2.2)⟩
  exact sq x u y v xy xv uy ((rep u u y v ((exact_tint i).trans (exact_tint j).symm)).mp uy)

theorem total_weight [DecidableEq T] [Fintype T] (s : Finset X) (P : (T → Fin 3) → X → Prop)
    (w : ℝ) (probability : ∀ x, (∑ c, if P c x then Weight c else 0) = w) :
    ∑ c, ((s.filter (P c)).card : ℝ) * Weight c = s.card * w := by
  classical
  calc
    _ = ∑ c, ∑ x ∈ s, if P c x then Weight c else 0 := by
      apply sum_congr rfl
      intro c _
      rw [← sum_filter]
      simp
    _ = _ := by rw [sum_comm]; simp [probability]

theorem density_equal [Fintype X] [Fintype Y] [Fintype T] [DecidableEq T]
    {E : Finset (X × Y)} (sq : SquareFree E)
    {L : X → Finset T} {R : Y → Finset T} (rep : IntersectionCode E L R)
    (hl : ∀ x, (L x).card = m) (hr : ∀ y, (R y).card = m) :
    (E.card : ℝ) ≤ (2 + Real.sqrt 2)^m * (Fintype.card X + (Fintype.card Y : ℝ)) := by
  have bound (c : T → Fin 3) :
      ((E.filter fun e => Good c (L e.1) (R e.2)).card : ℝ) * Weight c ≤
      ((univ.filter fun x => Keep 0 c (L x)).card : ℝ) * Weight c +
      ((univ.filter fun y => Keep 1 c (R y)).card : ℝ) * Weight c := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_kept sq rep c) (weight_nonneg c)
  have h := sum_le_sum (s := univ) (fun c _ => bound c)
  rw [sum_add_distrib] at h
  have ew := total_weight E (fun c e => Good c (L e.1) (R e.2)) (prob^m * prob^m)
    (fun e => by rw [edge_mass,hl,hr])
  have lw := total_weight univ (fun c x => Keep 0 c (L x)) ((prob+prob^2)^m)
    (fun x => by rw [vertex_mass _ (Or.inl rfl),hl])
  have rw' := total_weight univ (fun c y => Keep 1 c (R y)) ((prob+prob^2)^m)
    (fun y => by rw [vertex_mass _ (Or.inr rfl),hr])
  rw [ew,lw,rw',card_univ,card_univ,← add_mul] at h
  have e : prob + prob^2 = (2 + Real.sqrt 2) * (prob * prob) := by
    unfold prob
    nlinarith [root_two,congrArg (fun x : ℝ => x * Real.sqrt 2) root_two]
  rw [e,mul_pow,mul_pow,← mul_assoc _ ((2 + Real.sqrt 2)^m),mul_comm (_ + (_ : ℝ)) ((2 + Real.sqrt 2)^m)] at h
  exact le_of_mul_le_mul_right h (mul_pos (pow_pos prob_pos _) (pow_pos prob_pos _))

/-- Left and right padding occupy disjoint label banks. -/
def Bank (m : ℕ) (s : Finset T) : Finset (Fin m) :=
  univ.map (Fin.castLEEmb (Nat.sub_le m s.card))

theorem bank_size (m : ℕ) (s : Finset T) : (Bank m s).card = m - s.card := by
  simp [Bank]

/-- R.4 with arbitrary set sizes up to m and an arbitrary intersection lookup. -/
theorem density [Fintype X] [Fintype Y] [Fintype T] [DecidableEq T]
    {E : Finset (X × Y)} (sq : SquareFree E)
    {L : X → Finset T} {R : Y → Finset T} (rep : IntersectionCode E L R)
    (hl : ∀ x, (L x).card ≤ m) (hr : ∀ y, (R y).card ≤ m) :
    (E.card : ℝ) ≤ (2 + Real.sqrt 2)^m * (Fintype.card X + (Fintype.card Y : ℝ)) := by
  let A := fun x => (L x).disjSum ((Bank m (L x)).disjSum (∅ : Finset (Fin m)))
  let B := fun y => (R y).disjSum ((∅ : Finset (Fin m)).disjSum (Bank m (R y)))
  have code : IntersectionCode E A B := by
    intro x u y v e
    apply rep
    ext a
    simpa [A,B] using Finset.ext_iff.mp e (Sum.inl a)
  exact density_equal sq code (fun x => by simp [A,bank_size,Nat.add_sub_of_le (hl x)])
    (fun y => by simp [B,bank_size,Nat.add_sub_of_le (hr y)])

end SparseFO
