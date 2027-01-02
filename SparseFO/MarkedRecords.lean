module
public import SparseFO.SplitRecords

@[expose] public section
open Function Set
open scoped Classical
namespace SparseFO
variable {L T : ℕ → Type} {V P : Type}

def RecordSpace (L : ℕ → Type) (p : RealFO T P V) (C : Type) :=
  ∀ (X : Type) [Nonempty X] (D : StructureOn L X) (E : StructureOn T X)
    (M A B : Set X), M.Countable → SetFS D M B A → B ∪ A = univ →
    (∃ z, z ∈ A ∧ z ∈ B) → UnaryExtension D E →
    ∀ (I J : Type) [Finite I] [Finite J] (g : V → I ⊕ J),
    ∃ c : (I → X) → C, SeparatesRows A B
      (fun x y => RealSat E p (fun _ => ∅) (Sum.elim x y ∘ g)) c

theorem marked_records (L : ℕ → Type) [∀ n, Countable (L n)] (p : RealFO T P V) :
    ∃ C : Type, RecordSpace L p C := by
  induction p with
  | eq i j =>
    refine ⟨Set ℕ,?_⟩
    intro X _ D E M A B small fs _ _ _ I J _ _ g
    apply record_old small fs
    apply over_congr (over_equal D M (g i) (g j))
    intro v
    have h : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext u; cases u <;> rfl
    simp only [RealSat,h,comp_apply]
  | @atom _ _ n r v =>
    refine ⟨Set ℕ × Prop,?_⟩
    intro X _ D E M A B small fs _ _ ext I J _ _ g
    rcases ext.atom n r with h|⟨i,F,t⟩
    · have o : BinaryOver D M (fun x y => E n r ((Sum.elim x y ∘ g) ∘ v)) := by
        apply over_congr (over_pre (larger_base h (empty_subset M)) (g ∘ v))
        intro w
        dsimp only
        rw [show Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w from by funext z; cases z <;> rfl]
        exact Iff.rfl
      obtain ⟨c,e⟩ := record_old small fs o
      exact ⟨fun x => (c x,True),fun x x' y a b d f => e _ _ _ a b d (congrArg Prod.fst f)⟩
    cases e : g (v i) with
    | inl j =>
      refine ⟨fun x => (∅,F (x j)),fun x x' y _ _ _ k => ?_⟩
      simp only [RealSat,t,comp_apply,e,Sum.elim_inl]
      exact iff_of_eq (congrArg Prod.snd k)
    | inr j =>
      refine ⟨fun _ => (∅,True),fun x x' y _ _ _ _ => ?_⟩
      simp only [RealSat,t,comp_apply,e,Sum.elim_inr]
  | mark =>
    refine ⟨Unit,?_⟩
    intro X _ D E M A B _ _ _ _ _ I J _ _ g
    exact ⟨fun _ => (),fun _ _ _ _ _ _ _ => by simp [RealSat]⟩
  | neg _ ih =>
    obtain ⟨C,h⟩ := ih
    refine ⟨C,?_⟩
    intro X _ D E M A B m fs u b ext I J _ _ g
    obtain ⟨c,e⟩ := h X D E M A B m fs u b ext I J g
    exact ⟨c,fun x x' y a d z k => not_congr (e x x' y a d z k)⟩
  | conj _ _ ih jh =>
    obtain ⟨C,h⟩ := ih
    obtain ⟨F,t⟩ := jh
    refine ⟨C × F,?_⟩
    intro X _ D E M A B m fs u b ext I J _ _ g
    obtain ⟨c,e⟩ := h X D E M A B m fs u b ext I J g
    obtain ⟨d,f⟩ := t X D E M A B m fs u b ext I J g
    exact ⟨fun x => (c x,d x),fun x x' y a v z k =>
      and_congr (e _ _ _ a v z (congrArg Prod.fst k)) (f _ _ _ a v z (congrArg Prod.snd k))⟩
  | @allOf _ _ K _ _ ih =>
    choose C h using ih
    refine ⟨∀ i : K, C i,?_⟩
    intro X _ D E M A B m fs u b ext I J _ _ g
    choose c e using fun i => h i X D E M A B m fs u b ext I J g
    exact ⟨fun x i => c i x,fun x x' y a v z k =>
      forall_congr' fun i => e i _ _ _ a v z (congrFun k i)⟩
  | @ex _ _ K _ p ih =>
    obtain ⟨C,h⟩ := ih
    refine ⟨Set K → Set C,?_⟩
    intro X _ D E M A B m fs u b ext I J _ _ g
    exact quantified_record u b g (RealSat E p (fun _ => ∅))
      (fun s => h X D E M A B m fs u b ext _ _ (ExtendMask g s))
  | subst t f _ ih =>
    obtain ⟨C,h⟩ := ih
    refine ⟨C,?_⟩
    intro X _ D E M A B m fs u b ext I J _ _ g
    exact h X D E M A B m fs u b ext _ _ (g ∘ f)

theorem marked_matching (L : ℕ → Type)
    (p : Bare T TwoRoles) {C : Type} (h : RecordSpace L p C)
    {X : Type} [Nonempty X] {D : StructureOn L X} {E : StructureOn T X}
    {M A B : Set X} (small : M.Countable) (fs : SetFS D M B A)
    (cover : B ∪ A = univ) (base : ∃ z, z ∈ A ∧ z ∈ B) (ext : UnaryExtension D E)
    (a b : Set C → X) (ha : ∀ i, a i ∈ A) (hb : ∀ j, b j ∈ B)
    (matchbit : ∀ i j, AtPair E p (b i) (a j) ↔ i = j) : False := by
  obtain ⟨c,e⟩ := h X D E M A B small fs cover base ext Unit Unit Sum.swap
  have inj : Injective (fun i => c (Point (a i))) := by
    intro i j eq
    have g := e (Point (a i)) (Point (a j)) (Point (b i)) (fun _ => ha i) (fun _ => ha j)
      (fun _ => hb i) eq
    have t (k) : Sum.elim (Point (a k)) (Point (b i)) ∘ Sum.swap = AtTwo (b i) (a k) := by
      funext w; cases w <;> rfl
    dsimp only at g
    rw [t,t] at g
    exact (matchbit _ _).mp (g.mp ((matchbit _ _).mpr rfl))
  exact Function.cantor_surjective _
    (invFun_surjective inj)

end SparseFO
