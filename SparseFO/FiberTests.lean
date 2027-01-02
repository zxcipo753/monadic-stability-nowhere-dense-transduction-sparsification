module
public import SparseFO.Serialize
public import SparseFO.FamilyTests
public import SparseFO.CopyLadders

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {Ω : Type 1} {L T : ℕ → Type} {X Y : Ω → Type} {C V P : Type}
  {D : ∀ o, StructureOn L (X o)} {E : ∀ o, StructureOn T (Y o)}
  {q : ∀ o, C → X o → Y o}

/-- Tags need not give disjoint images. In particular, a singleton may
be represented by every element of one copy. -/
structure FiberTests (D : ∀ o, StructureOn L (X o)) (E : ∀ o, StructureOn T (Y o))
    (q : ∀ o, C → X o → Y o) : Prop where
  onto : ∀ o y, ∃ c x, q o c x = y
  same : ∀ c d, FamilyTest D (fun o (v : TwoRoles → _) =>
    q o c (v (.inl ())) = q o d (v (.inr ())))
  atom : ∀ k (r : T k) (t : Fin k → C),
    FamilyTest D (fun o v => E o k r (fun i => q o (t i) (v i)))

theorem fiber_test [Finite C] (a : FiberTests D E q) (p : RealFO T P V)
    (t : V → C) (M : ∀ o, P → Finset (Y o))
    (m : ∀ j c, FamilyTest D (fun o (v : Unit → _) => q o c (v ()) ∈ M o j)) :
    FamilyTest D (fun o v => RealSat (E o) p (M o) (fun i => q o (t i) (v i))) := by
  induction p with
  | eq i j => exact ft_pre (a.same (t i) (t j)) (AtTwo i j)
  | atom r f => exact ft_pre (a.atom _ r (t ∘ f)) f
  | mark j i => exact ft_pre (m j (t i)) (Point i)
  | neg _ ih => exact ft_not (ih t M m)
  | conj _ _ ih jh => exact ft_and (ih t M m) (jh t M m)
  | allOf _ ih => exact ft_all fun i => ih i t M m
  | subst g f _ ih => exact ft_pre (ih (t ∘ f) (fun o => M o ∘ g) (fun i => m (g i))) f
  | @ex P V I _ p ih =>
    apply ft_congr (ft_some fun s : I → C => ft_ex (ih (Sum.elim s t) M m))
    intro o v
    have eq (s : I → C) (w : I → X o) :
        (fun i => q o (Sum.elim s t i) (Sum.elim w v i)) =
          Sum.elim (fun i => q o (s i) (w i)) (fun i => q o (t i) (v i)) := by
      funext i; cases i <;> rfl
    simp only [RealSat,eq]
    constructor
    · exact fun ⟨_,_,e⟩ => ⟨_,e⟩
    rintro ⟨y,h⟩
    choose s w r using fun i => a.onto o (y i)
    exact ⟨s,w,by rwa [show (fun i => q o (s i) (w i)) = y from funext r]⟩

theorem family_low {K : Structures L} (low : SingletonBounds K) (mem : ∀ o, K _ (D o)) :
    SingletonBounds (RealFamily D) := by
  intro P _ p
  obtain ⟨n,b⟩ := low P p
  refine ⟨n,?_⟩
  rintro W F ⟨o,h⟩
  cases h
  exact b _ _ (mem o)

theorem fiber_bound [Finite C] (a : FiberTests D E q) (low : SingletonBounds (RealFamily D))
    (p : BlockFO T P 1 1) (M : ∀ o, P → Finset (Y o))
    (m : ∀ j c, FamilyTest D (fun o (v : Unit → _) => q o c (v ()) ∈ M o j)) :
    ∃ n, ∀ o, ¬ Ladder (Evaluate (E o) p (M o)) n := by
  let e := IndexEnum C
  let f (t : Fin (EnumSize C) × Fin (EnumSize C)) : Fin 1 ⊕ Fin 1 → C :=
    Sum.elim (fun _ => e.symm t.1) (fun _ => e.symm t.2)
  have each (t : Fin (EnumSize C) × Fin (EnumSize C)) : ∃ n, ∀ o, ¬ Ladder (fun x y : X o =>
      Evaluate (E o) p (M o) (fun _ => q o (e.symm t.1) x)
        (fun _ => q o (e.symm t.2) y)) n := by
    obtain ⟨b,h⟩ := fiber_test a p (f t) M m
    obtain ⟨n,ban⟩ := low Empty b
    refine ⟨n,?_⟩
    rintro o ⟨x,y,g⟩
    apply ban _ _ (family_mem D o) Empty.elim
    refine ⟨fun i _ => x i,fun j _ => y j,fun i j => ?_⟩
    apply (h o (Sum.elim (fun _ => x i) (fun _ => y j))).trans
    dsimp only
    rw [show (fun z => q o (f t z) (Sum.elim (fun _ => x i) (fun _ => y j) z)) =
      Sum.elim (fun _ => q o (e.symm t.1) (x i)) (fun _ => q o (e.symm t.2) (y j))
        by funext z; cases z <;> rfl]
    exact g i j
  choose n bound using each
  refine ⟨CopyBound n,?_⟩
  rintro o ⟨x,y,g⟩
  choose tag val hit using a.onto o
  let pos := fun w : Fin 1 → Y o => (e (tag (w 0)), val (w 0))
  let readPoint := fun t : Fin (EnumSize C) × X o => fun _ : Fin 1 => q o (e.symm t.1) t.2
  have inv (w : Fin 1 → Y o) : readPoint (pos w) = w := by
    funext i
    rw [Subsingleton.elim i 0]
    simp only [readPoint,pos,Equiv.symm_apply_apply,hit]
  apply copy_bound (R := fun u v => Evaluate (E o) p (M o) (readPoint u) (readPoint v))
    n (fun t => bound t o)
  exact ⟨pos ∘ x,pos ∘ y,fun i j => by dsimp only [comp_apply]; rw [inv,inv]; exact g i j⟩

end
end SparseFO
