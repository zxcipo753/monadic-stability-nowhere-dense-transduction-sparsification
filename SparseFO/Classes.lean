module
public import SparseFO.LocalTypes
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace SparseFO

variable {X T : Type} {n c p : ℕ}

abbrev PairEnv {A : Type} (x y : A) : Fin 2 → A := Fin.cons x (Fin.cons y Fin.elim0)

def RowColor (D : LocalData c p 2 T) (u : X → ℕ) (M : Marks c p X) (x : Fin c × X) :=
  (x.1, (fun t => M (t,x.2)), D X u M (u x.2) (PairEnv (some x) none),
    D X u M (u x.2) (PairEnv none none))

theorem project_pair (u : X → ℕ) (l : ℕ) (x y : Fin c × X) :
    Project u l (PairEnv x y) = PairEnv
      (if u x.2 = l then some x else none) (if u y.2 = l then some y else none) := by
  funext i
  fin_cases i <;> rfl

theorem outside_test {D : LocalData c p 2 T} {u : X → ℕ} {M : Marks c p X}
    {f : FO 3 c p 2} (hd : Reads D f) {x y z : Fin c × X}
    (eq : RowColor D u M x = RowColor D u M y)
    (hx : u x.2 ≠ u z.2) (hy : u y.2 ≠ u z.2) :
    Test (ClassTriples u) M f x z ↔ Test (ClassTriples u) M f y z := by
  have on := congrArg (fun t => t.2.2.1) eq
  have off := congrArg (fun t => t.2.2.2) eq
  apply hd X u M (PairEnv x z) (PairEnv y z) (Equiv.swap (u x.2) (u y.2))
  intro l
  rw [project_pair,project_pair]
  by_cases a : l = u x.2
  · subst l
    simpa only [Equiv.swap_apply_left,Ne.symm hx,Ne.symm hy,↓reduceIte] using! on
  by_cases b : l = u y.2
  · subst l
    simpa only [Equiv.swap_apply_right,a,Ne.symm a,Ne.symm hx,Ne.symm hy,↓reduceIte] using! off.symm
  simp only [Equiv.swap_apply_of_ne_of_ne a b,Ne.symm a,Ne.symm b,↓reduceIte]

theorem inside_test {D : LocalData c p 2 T} {u : X → ℕ} {M : Marks c p X}
    (f : FO 3 c p 2) {x y z : Fin c × X}
    (eq : RowColor D u M x = RowColor D u M y)
    (same : u x.2 = u y.2) (hx : x.2 ≠ z.2) (hy : y.2 ≠ z.2) :
    Test (ClassTriples u) M f x z ↔ Test (ClassTriples u) M f y z := by
  classical
  let g := Equiv.swap x.2 y.2
  have hu : ∀ v, u (g v) = u v := swap_color u same
  have ha : Automorphism (ClassTriples u) g := by
    intro t
    simp only [ClassTriples,Function.comp_apply,hu,g.injective.ne_iff]
  have hcol := swap_color (fun w t => M (t,w)) (x := x.2) (y := y.2)
    (congrArg (fun t => t.2.1) eq)
  have gm : ∀ v, M (LiftCopy c g v) = M v := fun v => congrFun (hcol v.2) v.1
  have tag := congrArg Prod.fst eq
  have gx : LiftCopy c g x = y := Prod.ext tag (Equiv.swap_apply_left _ _)
  have gz : LiftCopy c g z = z := Prod.ext rfl (Equiv.swap_apply_of_ne_of_ne hx.symm hy.symm)
  have hh : LiftCopy c g ∘ PairEnv x z = PairEnv y z := by
    funext i
    fin_cases i
    · exact gx
    · exact gz
  have h := holds_invariant g ha gm f (PairEnv x z)
  rw [hh] at h
  exact h.symm

theorem eight_rows {C : Type} [Fintype C] (v : Fin n → C)
    (h : Fintype.card C * 7 < n) :
    ∃ b : Fin 8 ↪o Fin n, ∀ i j, v (b i) = v (b j) := by
  classical
  obtain ⟨x,hx⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card v (by simpa using h :
    Fintype.card C * 7 < Fintype.card (Fin n))
  let s := Finset.univ.filter (fun i => v i = x)
  have hs : 8 ≤ s.card := hx
  let b : Fin 8 ↪o Fin n := (Fin.castLEOrderEmb hs).trans (s.orderEmbOfFin rfl)
  have hb (i : Fin 8) : v (b i) = x :=
    (Finset.mem_filter.mp (s.orderEmbOfFin_mem rfl (Fin.castLE hs i))).2
  exact ⟨b,fun i j => (hb i).trans (hb j).symm⟩

theorem class_ladder {D : LocalData c p 2 T} {u : X → ℕ} {M : Marks c p X}
    {f : FO 3 c p 2} (hd : Reads D f) (a b : Fin 8 → Fin c × X)
    (h : ∀ i j, Test (ClassTriples u) M f (a i) (b j) ↔ i ≤ j)
    (eq : ∀ i j, RowColor D u M (a i) = RowColor D u M (a j)) : False := by
  have diff (i j : Fin 8) (lt : i < j) : (a i).2 ≠ (a j).2 :=
    by
      have tag := congrArg Prod.fst (eq i j)
      exact fun e => lt.ne (ladder_injective h (Prod.ext tag e))
  have four (i j k l : Fin 8) (ij : i < j) (jk : j < k) (kl : k < l)
      (hi : u (a i).2 = u (b 3).2) (hj : u (a j).2 = u (b 3).2)
      (hk : u (a k).2 = u (b 3).2) (hl : u (a l).2 = u (b 3).2) : False := by
    have left : ∃ s, s ≤ j ∧ (a s).2 ≠ (b j).2 ∧ u (a s).2 = u (b 3).2 := by
      by_cases t : (a i).2 = (b j).2
      · exact ⟨j,le_rfl,fun w => diff i j ij (t.trans w.symm),hj⟩
      exact ⟨i,ij.le,t,hi⟩
    have right : ∃ t, j < t ∧ (a t).2 ≠ (b j).2 ∧ u (a t).2 = u (b 3).2 := by
      by_cases w : (a k).2 = (b j).2
      · exact ⟨l,jk.trans kl,fun r => diff k l kl (w.trans r.symm),hl⟩
      exact ⟨k,jk,w,hk⟩
    obtain ⟨s,ls,ds,es⟩ := left
    obtain ⟨t,lt,dt,et⟩ := right
    exact lt.not_ge ((h t j).mp ((inside_test f (eq s t) (es.trans et.symm) ds dt).mp
      ((h s j).mpr ls)))
  have left : ∃ s, s ≤ (3 : Fin 8) ∧ u (a s).2 ≠ u (b 3).2 := by
    by_contra! H
    exact four 0 1 2 3 (by decide) (by decide) (by decide) (H _ (by decide))
      (H _ (by decide)) (H _ (by decide)) (H _ (by decide))
  have right : ∃ t, (3 : Fin 8) < t ∧ u (a t).2 ≠ u (b 3).2 := by
    by_contra! H
    exact four 4 5 6 7 (by decide) (by decide) (by decide) (H _ (by decide))
      (H _ (by decide)) (H _ (by decide)) (H _ (by decide))
  obtain ⟨s,ls,ds⟩ := left
  obtain ⟨t,lt,dt⟩ := right
  exact lt.not_ge ((h t 3).mp ((outside_test hd (eq s t) ds dt).mp ((h s 3).mpr ls)))

theorem classes_stable (K : Family 3)
    (hK : ∀ X R, K X R → ∃ u, R = ClassTriples u) : MonadicallyStable K := by
  classical
  intro c p _ dom edge all
  obtain ⟨T,hT,D,hd⟩ := local_types edge
  let C := Fin c × (Fin c → Fin p → Bool) × T × T
  let _ := Fintype.ofFinite C
  obtain ⟨X,_,R,hR,M,e,he⟩ := all (Fintype.card C * 7 + 1)
  obtain ⟨u,rfl⟩ := hK X R hR
  obtain ⟨v,hv⟩ := eight_rows (C := C) (fun i => RowColor D u M (e (.inl i)).val)
    (Nat.lt_succ_self _)
  exact class_ladder hd (fun i => (e (.inl (v i))).val) (fun j => (e (.inr (v j))).val)
    (fun i j => (he (.inl (v i)) (.inr (v j))).trans v.le_iff_le) hv

end SparseFO
