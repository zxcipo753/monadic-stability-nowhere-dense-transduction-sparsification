module
public import SparseFO.Tuples
public import SparseFO.Logic

@[expose] public section
namespace SparseFO

variable {L : ℕ → Type} {P X I : Type} {m n : ℕ} {K : Structures L}

theorem tuple_bound_all [Finite P] [Finite I] (singles : SingletonBounds K)
    (f : RealFO L P (I ⊕ (Fin m ⊕ Fin n))) :
    ∃ N, ∀ X D, K X D → ∀ M t, ¬ Ladder (ParamTest D f M t) N := by
  cases m with
  | zero =>
    refine ⟨2,?_⟩
    rintro X D _ M t ⟨a,b,h⟩
    exact (show (0 : Fin 2) ≠ 1 by decide)
      (ladder_injective h (Subsingleton.elim (a 0) (a 1)))
  | succ m =>
    cases n with
    | zero =>
      refine ⟨2,?_⟩
      intro X D _ M t bad
      obtain ⟨a,b,h⟩ := ladder_flip (D := flip (ParamTest D f M t)) bad
      exact (show (0 : Fin 2) ≠ 1 by decide)
        (ladder_injective (D := flip (ParamTest D f M t)) (a := a) (b := b) h
          (Subsingleton.elim (a 0) (a 1)))
    | succ n => exact tuple_stability singles f

/-- A tuple of interpreted elements has a block of real representatives.
The rank bound works even for arbitrary restrictions and equivalences on
the representatives. Only the relation test has to be FO on those tuples. -/
structure SortBlock (X : Type) (n : ℕ) where
  domain : (Fin n → X) → Prop
  equivalence : Setoid {a // domain a}

abbrev Elements (S : SortBlock X n) := Quotient S.equivalence

def Respects (S : SortBlock X m) (T : SortBlock X n)
    (R : (Fin m → X) → (Fin n → X) → Prop) :=
  ∀ (a : {u // S.domain u}) (b : {v // T.domain v}) a' b',
    S.equivalence a a' → T.equivalence b b' → (R a.val b.val ↔ R a'.val b'.val)

def OnQuotients (S : SortBlock X m) (T : SortBlock X n)
    (R : (Fin m → X) → (Fin n → X) → Prop) (inv : Respects S T R) :
    Elements S → Elements T → Prop :=
  Quotient.lift₂ (fun a b => R a.val b.val)
    (fun a b a' b' ha hb => propext (inv a b a' b' ha hb))

theorem quotient_ladder (S : SortBlock X m) (T : SortBlock X n)
    (R : (Fin m → X) → (Fin n → X) → Prop) (inv : Respects S T R) (l : ℕ)
    (bad : Ladder (OnQuotients S T R inv) l) : Ladder R l := by
  obtain ⟨a,b,h⟩ := bad
  refine ⟨fun i => (a i).out.val,fun j => (b j).out.val,fun i j => ?_⟩
  have hit := h i j
  rw [← Quotient.out_eq (a i),← Quotient.out_eq (b j)] at hit
  exact hit

/-- Uniform in structures, the two quotient domains, all permitted
interpretations of the marks, and representatives of the parameters. -/
theorem full_rank [Finite P] [Finite I] (singles : SingletonBounds K)
    (f : RealFO L P (I ⊕ (Fin m ⊕ Fin n))) :
    ∃ d, ∀ X D, K X D → ∀ (M : P → Finset X) (t : I → X)
      (S : SortBlock X m) (T : SortBlock X n)
      (inv : Respects S T (ParamTest D f M t)),
      ¬ Tree (OnQuotients S T (ParamTest D f M t) inv) d (fun _ => True) := by
  obtain ⟨l,hl⟩ := tuple_bound_all singles f
  obtain ⟨d,hd⟩ := rank_from_ladders l
  exact ⟨d,fun X D hD M t S T inv => hd _ _ _ fun bad =>
    hl X D hD M t (quotient_ladder S T _ inv l bad)⟩

end SparseFO
