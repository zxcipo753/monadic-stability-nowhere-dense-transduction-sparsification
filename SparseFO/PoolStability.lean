module
public import SparseFO.PoolBounds

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X R S J I V P Q : Type} {L : ℕ → Type}
    {p : RealFO (PoolLang L) P V} {f : V → I ⊕ J}

theorem pool_ladder {n : ℕ} {D : StructureOn L X} {c : R} {M : P → Finset (X ⊕ R)}
    {x y : Fin n → X ⊕ R} {p : BlockFO (PoolLang L) P 1 1}
    (lad : ∀ i j, Evaluate (PoolBase D c) p M (fun _ => x i) (fun _ => y j) ↔ i ≤ j)
    (sz : 4 ≤ n) {u v : PoolColor P}
    (h : ∀ i, PoolClass c M (x i) = u) (g : ∀ i, PoolClass c M (y i) = v) :
    u = none ∧ v = none := by
  refine ⟨tail_ladder lad sz h,tail_ladder (x := y ∘ Fin.rev) (y := x ∘ Fin.rev)
    (D := D) (c := c) (M := M) (p := .subst id Sum.swap p) ?_ sz (fun _ => g _)⟩
  intro i j
  have e : Sum.elim (fun _ : Fin 1 => y i.rev) (fun _ : Fin 1 => x j.rev) ∘ Sum.swap =
      Sum.elim (fun _ => x j.rev) (fun _ => y i.rev) := by funext z; cases z <;> rfl
  simp only [Evaluate,RealSat,comp_apply,comp_id,e]
  exact (lad j.rev i.rev).trans Fin.rev_le_rev

theorem pool_real {c : R} {M : P → Finset (X ⊕ R)} {x : I → X ⊕ R}
    (h : ∀ i, PoolClass c M (x i) = none) : ∃ a, x = Sum.inl ∘ a := by
  have e (i) : ∃ a, x i = Sum.inl a := by
    have g := h i
    cases d : x i with
    | inl => exact ⟨_,rfl⟩
    | inr => rw [d] at g; contradiction
  choose a t using e
  exact ⟨a,funext t⟩

theorem pool_stability {K : Structures L} (low : SingletonBounds K) [Finite P]
    (p : BlockFO (PoolLang L) P 1 1) :
    ∃ m, ∀ (X R : Type) [Nonempty X] [Infinite R] (D : StructureOn L X) (c : R),
      K X D → ∀ M, ¬ Ladder (Evaluate (PoolBase D c) p M) m := by
  obtain ⟨A,fin,q,t⟩ := pool_origin p
  have f := fun i => low _ (q i)
  unfold UniformBound at f
  choose l g using f
  let _ := Fintype.ofFinite A
  let n := univ.sup l + 4
  let C := PoolColor P × PoolColor P
  let _ := Fintype.ofFinite C
  let m := Fintype.card C * n + 1
  refine ⟨m,?_⟩
  rintro X R _ _ D c k M ⟨a,b,e⟩
  let w : Fin m → C := fun i => (PoolClass c M (a i 0),PoolClass c M (b i 0))
  obtain ⟨s,hs⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card w
    (show Fintype.card C * n < Fintype.card (Fin m) by simp [m])
  let S := univ.filter (fun i => w i = s)
  have hn : n ≤ S.card := Nat.le_of_lt hs
  let j : Fin n ↪o Fin m := (Fin.castLEOrderEmb hn).trans (S.orderEmbOfFin rfl)
  have h (i) : w (j i) = s := (mem_filter.mp (S.orderEmbOfFin_mem rfl (Fin.castLE hn i))).2
  let x i := a (j i) 0
  let y i := b (j i) 0
  have hit (i r) : Evaluate (PoolBase D c) p M (fun _ => x i) (fun _ => y r) ↔ i ≤ r := by
    rw [show (fun _ : Fin 1 => x i) = a (j i) by funext z; rw [Subsingleton.elim z 0],
      show (fun _ : Fin 1 => y r) = b (j r) by funext z; rw [Subsingleton.elim z 0]]
    exact (e _ _).trans j.le_iff_le
  obtain ⟨u,v⟩ := pool_ladder hit (by unfold n; omega) (u := s.1) (v := s.2)
    (fun i => congrArg Prod.fst (h i)) (fun i => congrArg Prod.snd (h i))
  obtain ⟨z,hz⟩ := pool_real (x := x) (c := c) (M := M) fun i => (congrArg Prod.fst (h i)).trans u
  obtain ⟨r,hr⟩ := pool_real (x := y) (c := c) (M := M) fun i => (congrArg Prod.snd (h i)).trans v
  obtain ⟨i,hi⟩ := t X R D c M
  apply bound_lift (g i) (show l i ≤ n by have := le_sup (f := l) (mem_univ i); unfold n; omega)
    k (LeftPaint M)
  refine ⟨fun j _ => z j,fun j _ => r j,fun j k => (hi _).symm.trans ?_⟩
  have eq : Sum.inl (β := R) ∘ Sum.elim (fun _ : Fin 1 => z j) (fun _ : Fin 1 => r k) =
      Sum.elim (fun _ => x j) (fun _ => y k) := by rw [hz,hr]; funext w; cases w <;> rfl
  rw [eq]
  exact hit _ _

end
end SparseFO
