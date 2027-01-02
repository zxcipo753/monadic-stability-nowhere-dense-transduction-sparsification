module
public import SparseFO.Sectors
public import SparseFO.Sampling

@[expose] public section
open Function Filter
open scoped Classical
namespace SparseFO

variable {X C : Type} {n c p : ℕ} {u : X → C} {E : X → X → Prop}

def BinaryGraph (E : X → X → Prop) : Rel 2 X := fun a => E (a 0) (a 1)

def Divides (E : X → X → Prop) (u : X → C) :=
  ∃ A B : X → Prop, ∀ x y, E x y ↔
    (u x = u y ∧ E x y) ∨ (A x ∧ B y) ∨ (B x ∧ A y)

theorem piece_truth (h : Divides E u) (M : Marks c p X) (f : FO 2 c p n) :
    PiecewiseTest u (Holds (BinaryGraph E) M f) := by
  induction f with
  | eq i j =>
    have t := piece_two (u := u) (c := c) i j Eq
    have eq (a : Fin _ → Fin c × X) : (u (a i).2 = u (a j).2 ∧ a i = a j) ↔ a i = a j :=
      and_iff_right_of_imp fun e => by rw [e]
    simp_rw [eq] at t
    exact t
  | origin i j =>
    have t := piece_two (u := u) (c := c) i j (fun x y => x.2 = y.2)
    have eq (a : Fin _ → Fin c × X) : (u (a i).2 = u (a j).2 ∧ (a i).2 = (a j).2) ↔
        (a i).2 = (a j).2 := and_iff_right_of_imp (congrArg u)
    simp_rw [eq] at t
    exact t
  | tag i t => exact piece_one i (fun x => x.1 = t)
  | mark i t => exact piece_one i (fun x => M x t = true)
  | atom v =>
    obtain ⟨A,B,g⟩ := h
    have t := piece_combine (piece_two (u := u) (c := c) (v 0) (v 1) (fun x y => E x.2 y.2))
      (piece_combine
        (piece_combine (piece_one (v 0) (fun x => A x.2)) (piece_one (v 1) (fun y => B y.2)) And)
        (piece_combine (piece_one (v 0) (fun x => B x.2)) (piece_one (v 1) (fun y => A y.2)) And) Or) Or
    simp_rw [← g] at t
    exact t
  | neg _ ih => exact piece_combine ih ih (fun x _ => ¬ x)
  | conj _ _ ha hb => exact piece_combine ha hb And
  | ex _ ih => exact piece_exists ih

theorem sector_concentration (h : Divides E u) {M : Marks c p X} {f : FO 2 c p 2}
    {a b : ℕ → Fin c × X} (lad : ∀ i j, Test (BinaryGraph E) M f (a i) (b j) ↔ i ≤ j)
    (U : Ultrafilter ℕ) (top : (U : Filter ℕ) ≤ atTop) :
    ∃ l, Mean U fun i => u (a i).2 = l := by
  obtain ⟨T,_,d,read⟩ := piece_truth h M f
  let L := fun i => u (a i).2
  let col := fun i => (d (L i) (PairEnv (some (a i)) none), d (L i) (PairEnv none none))
  obtain ⟨v,hv⟩ := frequent_color U col
  by_contra fail
  have away (l : C) : Mean U (fun i => L i ≠ l) :=
    (mean_neg U _).mpr fun g => fail ⟨l,g⟩
  obtain ⟨i,hi⟩ := hv.exists
  obtain ⟨j,hj,ne⟩ := (hv.and (away (L i))).exists
  obtain ⟨k,hk,far,lt⟩ := (hv.and ((away (u (b (max i j)).2)).and
    ((eventually_gt_atTop (max i j)).filter_mono top))).exists
  let z := b (max i j)
  have early : ∃ l, l ≤ max i j ∧ col l = v ∧ L l ≠ u z.2 := by
    by_cases g : L i = u z.2
    · exact ⟨j,le_max_right _ _,hj,fun t => ne (t.trans g.symm)⟩
    exact ⟨i,le_max_left _ _,hi,g⟩
  obtain ⟨l,le,hl,off⟩ := early
  have eq := hl.trans hk.symm
  have pr (i) (r : C) : PortionAt u r (PairEnv (a i) z) =
      PairEnv (if L i = r then some (a i) else none) (if u z.2 = r then some z else none) := by
    funext j; fin_cases j <;> rfl
  apply lt.not_ge
  apply (lad k (max i j)).mp
  refine (read (PairEnv (a l) z) (PairEnv (a k) z) (Equiv.swap (L l) (L k)) ?_).mp
    ((lad l (max i j)).mpr le)
  change L k ≠ u z.2 at far
  intro r
  rw [pr,pr]
  by_cases t : r = L l
  · subst r
    simpa only [Equiv.swap_apply_left,Ne.symm off,Ne.symm far,↓reduceIte] using! congrArg Prod.fst eq
  by_cases s : r = L k
  · subst r
    simpa only [Equiv.swap_apply_right,t,Ne.symm t,Ne.symm off,Ne.symm far,↓reduceIte]
      using! (congrArg Prod.snd eq).symm
  simp only [Equiv.swap_apply_of_ne_of_ne t s,Ne.symm t,Ne.symm s,↓reduceIte]

end SparseFO
