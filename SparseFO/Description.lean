module
public import SparseFO.AllowedCertificates

@[expose] public section
open Function
namespace SparseFO

/-- The integer levels are a topological ordering. A unary image of
a subset uses a list with one entry and threshold one. A pair is
specified by its ternary graph, with domain the projection to the
first two arguments. -/
inductive SortEntry {L : ℕ → Type} {I A : Type} (P : SortBook L I A)
    (level : I → ℕ) (i : I) : Type 1 where
  | origin : i = P.real → SortEntry P level i
  | pair (l r : I) (s : ℕ) (test : RawTable L I A (TwoRoles ⊕ Unit)) :
      level l < level i → level r < level i → 0 < s → SortEntry P level i
  | many (l : I) (k t : ℕ) (test : RawTable L I A (Fin k ⊕ Unit)) :
      level l < level i → 0 < t → 2*t ≤ k+1 → SortEntry P level i

/-- U contains the data predicates. The additional summand I of the
visible unary vocabulary is reserved for sort tags. -/
structure Description (L : ℕ → Type) (I A U B : Type) where
  book : SortBook L I A
  level : I → ℕ
  step : ∀ i, SortEntry book level i
  colors : U → RawTable L I A Unit
  pairs : B → RawTable L I A TwoRoles
  bound : B → ℕ
  positive : ∀ b, 0 < bound b
  reader : ∀ n, L (n+1) → Sentence (I ⊕ U) B Empty (n+1)

variable {L : ℕ → Type} {I A U B X J : Type} [DecidableEq I] [Finite A]
    {P : SortBook L I A} {D : StructureOn L X} {M : Set X} {C : QAtlas P D M}
    {i : I} {level : I → ℕ} [Finite I]

def TypedTable [Finite J] (P : SortBook L I A) (p : RawTable L I A J) (t : J → I) :
    Bare L Empty :=
  .conj (InvarianceCheck P p) (QFor (QIf (QLift P p) (QAll fun j => QTag j (t j))))

theorem typed_table [Finite J] (P : SortBook L I A) (p : RawTable L I A J)
    (t : J → I) (D : StructureOn L X) :
    Interp D (TypedTable P p t) Empty.elim ↔
    InvariantTable P D p ∧ ∀ v, (QLift P p).run D v → ∀ j, (v j).1 = t j :=
  and_congr (invariance_check P D p) (q_for (QIf (QLift P p) (QAll fun j => QTag j (t j))) D)

def EntryCheck : SortEntry P level i → Bare L Empty
  | .origin _ => QConst True
  | .pair l r s p _ _ _ => .conj (TypedTable P p (Sum.elim (AtTwo l r) (Point i)))
      (PairTests (QLift P p) i l r s)
  | .many l _ t p _ _ _ => .conj (TypedTable P p (Sum.elim (fun _ => l) (Point i)))
      (ListTests (QLift P p) i l t)

theorem entry_allowed (h : BookLinked P D M C)
    (same : ∀ i (x y : QFiber P D i), C ⟨i,x⟩ = C ⟨i,y⟩) (e : SortEntry P level i)
    (ok : Interp D (EntryCheck e) Empty.elim)
    (step : ∀ j, level j < level i → ∀ x : QNode P D, x.1 = j → AllowedPoint D M (C x) x.2)
    (z : QNode P D) (hz : z.1 = i) : AllowedPoint D M (C z) z.2 := by
  cases e with
  | origin eq =>
    obtain ⟨a,rfl⟩ := (real_range P z).mp (hz.trans eq)
    exact book_real h a
  | pair l r s p hl hr _ =>
    exact allowed_pair_test (s := s) h (QLift P p) ok.2 (step l hl) (step r hr) z hz
  | many l k t p hl pos big =>
    exact allowed_list_test h same (QLift P p) pos big ok.2 (step l hl) z hz

variable (F : Description L I A U B)

def SortCheck : Bare L Empty :=
  .conj (KernelCheck F.book) (.allOf fun i => EntryCheck (F.step i))

theorem sorts_allowed (ok : Interp D (SortCheck F) Empty.elim) (el : ElementaryBase D M) :
    ∃ C : QAtlas F.book D M, BookLinked F.book D M C ∧
      ∀ z : QNode F.book D, AllowedPoint D M (C z) z.2 := by
  obtain ⟨C,h,same⟩ := book_charts F.book el
  refine ⟨C,h,?_⟩
  have go (n : ℕ) (i : I) (e : F.level i < n) (z : QNode F.book D) (hz : z.1 = i) :
      AllowedPoint D M (C z) z.2 := by
    induction n generalizing i z with
    | zero => omega
    | succ n ih =>
      exact entry_allowed h same (F.step i) (ok.2 i)
        (fun j lt => ih j (by omega)) z hz
  intro z
  exact go _ z.1 (Nat.lt_succ_self _) z rfl

def UnaryExpr : I ⊕ U → QExpr F.book Unit
  | .inl i => QTag () i
  | .inr u => QLift F.book (F.colors u)

def PairExpr (b : B) : QExpr F.book TwoRoles := QLift F.book (F.pairs b)

def QFacts (D : StructureOn L X) : Facts (I ⊕ U) B Empty (QNode F.book D) :=
  ⟨fun u x => (UnaryExpr F u).run D (Point x),fun b => QBinary (PairExpr F b) D,Empty.elim⟩

def StoredCheck [Finite U] [Finite B] : Bare L Empty :=
  .conj (.allOf fun u => InvarianceCheck F.book (F.colors u))
    (.allOf fun b => .conj (InvarianceCheck F.book (F.pairs b))
      (QBan (PairExpr F b) (F.bound b)))

theorem stored_check [Finite U] [Finite B] (D : StructureOn L X) :
    Interp D (StoredCheck F) Empty.elim ↔
      (∀ u, InvariantTable F.book D (F.colors u)) ∧
      ∀ b, InvariantTable F.book D (F.pairs b) ∧
        ¬ RectangleOf ((QFacts F D).binary b) (F.bound b) :=
  and_congr (forall_congr' fun u => invariance_check _ D (F.colors u))
    (forall_congr' fun b => and_congr (invariance_check _ D (F.pairs b))
      (q_ban (PairExpr F b) D (F.bound b)))

end SparseFO
