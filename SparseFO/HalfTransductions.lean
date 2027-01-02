module
public import SparseFO.ChangeReduct
public import SparseFO.StableEncoder

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {P X : Type} {K : Structures L} {c n : ℕ}

/-- The definition by transductions of half-graphs, with both sides
of the selected domain accounted for by an equivalence. -/
def HasHalf (K : Structures L) (T : GraphScheme L P c) (n : ℕ) :=
  ∃ (X : Type) (_ : Finite X) (D : StructureOn L X), K X D ∧ ∃ (M : P → Finset X)
    (f : (Fin n ⊕ Fin n) ≃ {z // ChosenDomain T D M z}),
      ∀ i j, ChosenGraph T D M (f i).val (f j).val ↔ Half n i j

def HalfStable (K : Structures L) :=
  ∀ c : ℕ, 0 < c → ∀ P : Type, [Finite P] → ∀ T : GraphScheme L P c, ∃ n, ¬ HasHalf K T n

theorem bounds_to_half (low : SingletonBounds K) : HalfStable K := by
  intro c _ P _ T
  obtain ⟨n,ban⟩ := stable_schemes low T
  refine ⟨n,?_⟩
  rintro ⟨X,_,D,m,M,f,g⟩
  exact ban _ _ m M ⟨fun i => (f (.inl i)).val,fun j => (f (.inr j)).val,
    fun i j => g (.inl i) (.inr j)⟩

def SideMarks (M : P → Finset X) (a b : Fin n → X) : Fin 2 ⊕ P → Finset X :=
  Sum.elim (fun t => if t = 0 then univ.image a else univ.image b) M

def TwoCopies (p : BlockFO L P 1 1) : GraphScheme L (Fin 2 ⊕ P) 2 where
  dom t := .mark (.inl t) ()
  edge t u := if t = u then .neg (.eq false false) else
    .subst Sum.inr (Sum.elim (fun _ => decide (t ≠ 0)) (fun _ => decide (t = 0))) p

def PutSides (a b : Fin n → X) : Fin n ⊕ Fin n → Fin 2 × X :=
  Sum.elim (fun i => (0,a i)) (fun j => (1,b j))

theorem put_sides (D : StructureOn L X) (M : P → Finset X) (p : BlockFO L P 1 1)
    (a b : Fin n → X) (ha : Injective a) (hb : Injective b) :
    ∃ f : (Fin n ⊕ Fin n) ≃ {z // ChosenDomain (TwoCopies p) D (SideMarks M a b) z},
      ∀ i, (f i).val = PutSides a b i := by
  have ok (i) : ChosenDomain (TwoCopies p) D (SideMarks M a b) (PutSides a b i) := by
    cases i with
    | inl i => exact show a i ∈ univ.image a from mem_image_of_mem a (mem_univ i)
    | inr j =>
      change b j ∈ (if (1 : Fin 2) = 0 then univ.image a else univ.image b)
      rw [ite_eq_right (by decide)]
      exact mem_image_of_mem b (mem_univ j)
  let f := fun i => (⟨_,ok i⟩ : {z // ChosenDomain (TwoCopies p) D (SideMarks M a b) z})
  have inj : Injective f := by
    intro i j h
    have e : PutSides a b i = PutSides a b j := congrArg Subtype.val h
    cases i <;> cases j <;> simp_all only [PutSides,Sum.elim_inl,Sum.elim_inr,Prod.mk.injEq,
      ha.eq_iff,hb.eq_iff,zero_ne_one,one_ne_zero,true_and,false_and]
  have onto : Surjective f := by
    rintro ⟨⟨t,x⟩,h⟩
    change x ∈ (if t = 0 then univ.image a else univ.image b) at h
    split at h
    · rename_i e
      subst t
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨.inl i,rfl⟩
    rename_i e
    have t1 : t = 1 := by omega
    subst t
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact ⟨.inr j,rfl⟩
  exact ⟨Equiv.ofBijective f ⟨inj,onto⟩,fun _ => rfl⟩

end
end SparseFO
