module
public import SparseFO.PoolSchedule

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable {k t s : ℕ}

def ListReady (D : PoolData L X) (n t : ℕ)
    (p : Bare (PoolLang L) (Fin k)) (r : Bare (PoolLang L) (Fin k ⊕ Fin k)) :=
  0 < t ∧ 2*t ≤ k+1 ∧
  (∀ o v, Interp (D o) p v → ∀ i, LevelAt (v i) ≤ n) ∧
  (∀ o, Equivalence (fun a b => Interp (D o) r (Sum.elim a b))) ∧
  ∀ o, ∀ u : Finset (Fin k), u.card = t → ∀ a b, Interp (D o) p a → Interp (D o) p b →
    (∀ i ∈ u, a i = b i) → Interp (D o) r (Sum.elim a b)

def PairReady (D : PoolData L X) (n s : ℕ) (b : Bare (PoolLang L) TwoRoles) :=
  (∀ o v, Interp (D o) b v → ∀ i, LevelAt (v i) ≤ n) ∧
  ∀ o, ¬ RectangleOf (fun x y => Interp (D o) b (AtTwo x y)) s

def ListRealized (E : PoolData L X) (n : ℕ)
    (p : Bare (PoolLang L) (Fin k)) (r : Bare (PoolLang L) (Fin k ⊕ Fin k))
    (g : Bare (PoolLang L) (Fin k ⊕ Unit)) :=
  ∀ o, (∀ a x, RuleGraph (E o) g a x → Interp (E o) p a ∧ LevelAt x = n+1) ∧
    (∀ a, Interp (E o) p a → ∃ x, RuleGraph (E o) g a x) ∧
    ∀ a b x y, RuleGraph (E o) g a x → RuleGraph (E o) g b y →
      (x = y ↔ Interp (E o) r (Sum.elim a b))

def PairRealized (E : PoolData L X) (n : ℕ) (b : Bare (PoolLang L) TwoRoles)
    (g : Bare (PoolLang L) (TwoRoles ⊕ Unit)) :=
  ∀ o, (∀ a x, RuleGraph (E o) g a x → Interp (E o) b a ∧ LevelAt x = n+1) ∧
    (∀ a, Interp (E o) b a → ∃ x, RuleGraph (E o) g a x) ∧
    ∀ a b x y, RuleGraph (E o) g a x → RuleGraph (E o) g b y → (x = y ↔ a = b)

instance parcelDefault {A : Type} : Inhabited (Parcel A) := ⟨.num 0⟩

def PoolRow (D : PoolData L X) (r : Bare (PoolLang L) (Fin k ⊕ Fin k)) (o : Ω)
    (v : Fin k → UniverseAt (X o)) :=
  {a | Interp (D o) r (Sum.elim v a)}

def RowSlot (D : PoolData L X) (r : Bare (PoolLang L) (Fin k ⊕ Fin k)) (o : Ω)
    (v : Fin k → UniverseAt (X o)) :=
  Packed (invFun (PoolRow D r o) (PoolRow D r o v))

theorem row_slot (D : PoolData L X) (r : Bare (PoolLang L) (Fin k ⊕ Fin k)) (o : Ω)
    (e : Equivalence (fun a b => Interp (D o) r (Sum.elim a b))) (v w) :
    RowSlot D r o v = RowSlot D r o w ↔ Interp (D o) r (Sum.elim v w) := by
  let f := PoolRow D r o
  have hit (a) : f (invFun f (f a)) = f a := invFun_eq ⟨_,rfl⟩
  have rel : f v = f w ↔ Interp (D o) r (Sum.elim v w) := by
    constructor
    · intro h
      have t : w ∈ f w := e.refl _
      rwa [← h] at t
    intro h
    exact Set.ext fun _ => ⟨e.trans (e.symm h),e.trans h⟩
  exact ⟨fun h => rel.mp ((hit v).symm.trans ((congrArg f (packed_inj h)).trans (hit w))),
    fun h => congrArg (Packed ∘ invFun f) (rel.mpr h)⟩

variable {p : Bare (PoolLang L) (Fin k)} {r : Bare (PoolLang L) (Fin k ⊕ Fin k)}
    {b : Bare (PoolLang L) TwoRoles}

def ListLayer (h : ListReady D n t p r) : RawLayer D n (Fin k) where
  live o := Interp (D o) p
  slot := RowSlot D r
  small := h.2.2.1
  dom := ft_test D p
  ker := by
    apply ft_congr (ft_and (ft_pre (ft_test D p) Sum.inl)
      (ft_and (ft_pre (ft_test D p) Sum.inr) (ft_test D r)))
    intro o v
    rw [row_slot D r o (h.2.2.2.1 o),show Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v by
      funext i; cases i <;> rfl]

def PairLayer (h : PairReady D n s b) : RawLayer D n TwoRoles where
  live o := Interp (D o) b
  slot _ := Packed
  small := h.1
  dom := ft_test D b
  ker := by
    have a := ft_all (F := fun i o (v : TwoRoles ⊕ TwoRoles → UniverseAt (X o)) =>
      v (.inl i) = v (.inr i)) fun i => ft_eq D (Sum.inl i) (Sum.inr i)
    apply ft_congr (ft_and (ft_pre (ft_test D b) Sum.inl)
      (ft_and (ft_pre (ft_test D b) Sum.inr) a))
    intro o v
    rw [packed_inj.eq_iff,funext_iff]
    rfl

theorem list_allowed (d : Ready D n) (h : ListReady D n t p r) :
    LayerAllowed (PoolLayer (ListLayer h)) := by
  apply layer_fits _ (pool_language _ d) h.1 h.2.1
  intro o u sz a b ha hb e
  exact congrArg (FreshSlot n) ((row_slot D r o (h.2.2.2.1 o) a b).mpr
    (h.2.2.2.2 o u sz a b ha hb e))

theorem pair_allowed (d : Ready D n) (h : PairReady D n s b) :
    LayerAllowed (PoolLayer (PairLayer h)) :=
  layer_pair _ (pool_language _ d) s h.2

end
end SparseFO
