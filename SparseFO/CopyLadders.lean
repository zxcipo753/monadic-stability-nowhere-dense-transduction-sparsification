module
public import SparseFO.MarkedSorts
public import SparseFO.GraphSchemes

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {c : ℕ} {X P : Type} {L : ℕ → Type} {K : Structures L}

def CopyBound (n : Fin c × Fin c → ℕ) := Fintype.card (Fin c × Fin c) * (univ.sup n) + 1

theorem copy_bound {R : Fin c × X → Fin c × X → Prop} (n : Fin c × Fin c → ℕ)
    (ban : ∀ t : Fin c × Fin c, ¬ Ladder (fun x y => R (t.1,x) (t.2,y)) (n t)) :
    ¬ Ladder R (CopyBound n) := by
  rintro ⟨x,y,h⟩
  let tags := fun i => ((x i).1,(y i).1)
  obtain ⟨t,ht⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card tags
    (show Fintype.card (Fin c × Fin c) * univ.sup n < Fintype.card (Fin (CopyBound n)) by
      rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  let s := univ.filter fun i => tags i = t
  have many : n t ≤ s.card := le_trans (le_sup (f := n) (mem_univ _)) ht.le
  let e := (Fin.castLEOrderEmb many).trans (s.orderEmbOfFin rfl)
  have eq (i) : tags (e i) = t :=
    (mem_filter.mp (s.orderEmbOfFin_mem rfl (Fin.castLE many i))).2
  apply ban t
  refine ⟨fun i => (x (e i)).2,fun i => (y (e i)).2,fun i j => ?_⟩
  have ex : (t.1,(x (e i)).2) = x (e i) := by
    have p : t.1 = (x (e i)).1 := (congrArg Prod.fst (eq i)).symm
    rw [p]
  have ey : (t.2,(y (e j)).2) = y (e j) := by
    have p : t.2 = (y (e j)).1 := (congrArg Prod.snd (eq j)).symm
    rw [p]
  dsimp only
  rw [ex,ey]
  exact (h _ _).trans e.map_rel_iff

def SchemeTest (T : GraphScheme L P c) (t : Fin c × Fin c) : BlockFO L P 1 1 :=
  let x : Fin 1 ⊕ Fin 1 := .inl 0
  let y : Fin 1 ⊕ Fin 1 := .inr 0
  .conj (if t.1 = t.2 then .neg (.eq x y) else .eq x x)
    (.conj (.subst id (EndPair x y) (T.edge t.1 t.2)) (.subst id (EndPair y x) (T.edge t.2 t.1)))

theorem scheme_test (T : GraphScheme L P c) (D : StructureOn L X)
    (m : P → Finset X) (t : Fin c × Fin c) (x y : X) :
    Evaluate D (SchemeTest T t) m (fun _ => x) (fun _ => y) ↔
      ChosenGraph T D m (t.1,x) (t.2,y) := by
  have e (a b : Fin 1 ⊕ Fin 1) (v : Fin 1 ⊕ Fin 1 → X) :
      v ∘ EndPair a b = EndPair (v a) (v b) := by funext i; cases i <;> rfl
  by_cases h : t.1 = t.2 <;>
    simp [SchemeTest,ChosenGraph,ReadEdge,Evaluate,RealSat,e,h]

theorem stable_schemes [Finite P] (low : SingletonBounds K) (T : GraphScheme L P c) :
    ∃ n, ∀ X D, K X D → ∀ m : P → Finset X, ¬ Ladder (ChosenGraph T D m) n := by
  have obtainBound (t) := low P (SchemeTest T t)
  unfold UniformBound at obtainBound
  choose n hn using obtainBound
  refine ⟨CopyBound n,fun X D k m => copy_bound n ?_⟩
  rintro t ⟨a,b,h⟩
  exact hn t _ _ k m ⟨fun i _ => a i,fun j _ => b j,
    fun i j => (scheme_test T D m t _ _).trans (h i j)⟩

theorem stable_dependent (low : SingletonBounds K) : MonadicallyDependent K := by
  intro c _ P _ T
  obtain ⟨n,ban⟩ := stable_schemes low T
  let e := Fintype.equivFin (Fin n ⊕ Fin n)
  let R := fun x y => Half n (e.symm x) (e.symm y)
  refine ⟨_,R,⟨?_,?_⟩,?_⟩
  · intro x
    unfold R
    cases e.symm x <;> exact id
  · intro x y
    unfold R
    cases e.symm x <;> cases e.symm y <;> exact id
  rintro ⟨X,_,D,k,m,f,h⟩
  apply ban _ _ k m
  refine ⟨fun i => (f (e (.inl i))).val,fun j => (f (e (.inr j))).val,fun i j => ?_⟩
  exact (h _ _).trans (by simp [R,Half])

theorem stable_code_growth {k : ℕ} [Finite P] (low : SingletonBounds K)
    (φ : CodeFormula L P k) (pos : 0 < k) {ε : ℝ} (eps : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Type) [Finite X] (D : StructureOn L X), K X D →
      ∀ (M : P → Finset X) (A B : Finset X), DisjointCodes A B (IsCode D φ M) →
        (B.card : ℝ) ≤ C*(1+A.card : ℝ)^(1+ε) :=
  tuple_code_growth (stable_dependent low) φ pos eps

end
end SparseFO
