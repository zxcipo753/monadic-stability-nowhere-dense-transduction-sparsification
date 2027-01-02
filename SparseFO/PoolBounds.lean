module
public import SparseFO.PoolQuantifier

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X R S J I V P Q : Type} {L : ℕ → Type}
    {p : RealFO (PoolLang L) P V} {f : V → I ⊕ J}

theorem pool_origin (p : RealFO (PoolLang L) P I) :
    ∃ (A : Type) (_ : Finite A) (q : A → RealFO L P I),
      ∀ (X R : Type) [Nonempty X] [Infinite R] (D : StructureOn L X) (c : R)
        (M : P → Finset (X ⊕ R)), ∃ i, ∀ a,
        RealSat (PoolBase D c) p M (Sum.inl ∘ a) ↔ RealSat D (q i) (LeftPaint M) a := by
  obtain ⟨A,h,q,b,_,t⟩ := split_pool p (Sum.inl (β := Empty))
  exact ⟨A,h,q,fun X R _ _ D c M => ⟨_,fun a => t X R D c M a Empty.elim⟩⟩

theorem pool_uniform (p : Bare (PoolLang L) I) :
    ∃ q : Bare L I, ∀ (X R : Type) [Nonempty X] [Infinite R] (D : StructureOn L X)
      (c : R) (a : I → X), Interp (PoolBase D c) p (Sum.inl ∘ a) ↔ Interp D q a := by
  obtain ⟨A,h,q,b,e,t⟩ := split_pool p (Sum.inl (β := Empty))
  refine ⟨q (b ℕ 0 (fun _ => ∅) Empty.elim),?_⟩
  intro X R _ _ D c a
  refine (t X R D c Empty.elim a Empty.elim).trans ?_
  rw [show LeftPaint (Empty.elim : Empty → Finset (X ⊕ R)) = Empty.elim by funext i; exact i.elim,
    show RightPaint (Empty.elim : Empty → Finset (X ⊕ R)) = fun _ => ∅ by funext i; exact i.elim,
    e R ℕ c 0 Empty.elim Empty.elim ⟨fun j => j.elim,fun j => j.elim⟩]
  rfl

abbrev PoolColor (P : Type) := Option (Prop × (P → Prop))

def PoolClass (c : R) (M : P → Finset (X ⊕ R)) : X ⊕ R → PoolColor P
  | .inl _ => none
  | .inr r => some (r = c,fun p => .inr r ∈ M p)

theorem pool_permute (D : StructureOn L X) (M : P → Finset (X ⊕ R)) (c : R)
    (x y : X ⊕ R) {u : Prop × (P → Prop)}
    (a : PoolClass c M x = some u) (b : PoolClass c M y = some u)
    (p : RealFO (PoolLang L) P I) (v : I → X ⊕ R) :
    RealSat (PoolBase D c) p M (Equiv.swap x y ∘ v) ↔ RealSat (PoolBase D c) p M v := by
  cases x with
  | inl => contradiction
  | inr x =>
    cases y with
    | inl => contradiction
    | inr y =>
      have same := Prod.mk.inj (Option.some.inj (a.trans b.symm))
      let s := Equiv.swap (Sum.inr (α := X) x) (.inr y)
      have fix (z : X) : s (.inl z) = .inl z := Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
      have anchor : s (.inr c) = .inr c := by
        by_cases e : x = y
        · simp [s,e]
        exact Equiv.swap_apply_of_ne_of_ne (fun h => e ((Sum.inr.inj h).symm.trans
          ((iff_of_eq same.1).mp (Sum.inr.inj h).symm).symm)) (fun h => e
            (((iff_of_eq same.1).mpr (Sum.inr.inj h).symm).trans (Sum.inr.inj h)))
      apply formula_action
      · rintro n (r|⟨t,i⟩|_) w
        · have g (l : Fin n → X) : Sum.inl ∘ l = s ∘ w ↔ Sum.inl ∘ l = w := by
            have h : s ∘ (Sum.inl ∘ l) = Sum.inl ∘ l := funext fun _ => fix _
            exact ⟨fun e => funext fun j => s.injective (congrFun (h.trans e) j),
              fun e => by rw [← e,h]⟩
          exact exists_congr fun l => and_congr (g l) Iff.rfl
        cases t
        · exact exists_congr fun z => (show s (w i) = Sum.inl z ↔ w i = Sum.inl z by
            rw [← fix z,s.injective.eq_iff,fix z])
        exact (show s (w i) = .inr c ↔ w i = .inr c by rw [← anchor,s.injective.eq_iff,anchor])
        exact Iff.rfl
      intro r z
      exact iff_of_eq (swap_color (fun w => w ∈ M r) (congrFun same.2 r) z)

theorem tail_ladder {n : ℕ} {D : StructureOn L X} {c : R} {M : P → Finset (X ⊕ R)}
    {x y : Fin n → X ⊕ R} {p : BlockFO (PoolLang L) P 1 1}
    (lad : ∀ i j, Evaluate (PoolBase D c) p M (fun _ => x i) (fun _ => y j) ↔ i ≤ j)
    (sz : 4 ≤ n) {u : PoolColor P} (h : ∀ i, PoolClass c M (x i) = u) : u = none := by
  cases u with
  | none => rfl
  | some u =>
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨1,by omega⟩
    let d : Fin n := ⟨2,by omega⟩
    let e : Fin n := ⟨3,by omega⟩
    have inj : Injective x := by
      intro i j eq
      exact ladder_injective lad (congrArg (fun z (_ : Fin 1) => z) eq)
    have l : ∃ i, i ≤ b ∧ x i ≠ y b := by
      by_cases m : x a = y b
      · exact ⟨b,le_rfl,fun r => (show b ≠ a by simp [b,a]) (inj (r.trans m.symm))⟩
      exact ⟨a,by simp [a,b,Fin.le_def],m⟩
    have r : ∃ i, b < i ∧ x i ≠ y b := by
      by_cases m : x e = y b
      · exact ⟨d,by simp [d,b,Fin.lt_def],fun r => (show d ≠ e by simp [d,e]) (inj (r.trans m.symm))⟩
      exact ⟨e,by simp [e,b,Fin.lt_def],m⟩
    obtain ⟨i,li,ni⟩ := l
    obtain ⟨j,lj,nj⟩ := r
    let v (t : Fin n) := Sum.elim (fun _ : Fin 1 => x t) (fun _ : Fin 1 => y b)
    have t := pool_permute D M c _ _ (h i) (h j) p (v i)
    have eq : Equiv.swap (x i) (x j) ∘ v i = v j := by
      funext k
      cases k
      · exact Equiv.swap_apply_left _ _
      exact Equiv.swap_apply_of_ne_of_ne ni.symm nj.symm
    rw [eq] at t
    exact (lj.not_ge ((lad j b).mp (t.mpr ((lad i b).mpr li)))).elim

end
end SparseFO
