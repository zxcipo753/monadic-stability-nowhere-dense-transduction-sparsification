module
public import SparseFO.Passage

@[expose] public section
namespace SparseFO

inductive Expr (A : Type) where
  | var (i : A)
  | apply (f : ℕ) {n : ℕ} (args : Fin n → Expr A)

variable {K A Y : Type} {k b m : ℕ} {T : ℕ → Option FormulaCode}
  {len : K → ℕ} {req : K → FormulaCode}

def TermEval (d : CountModel Y) (v : A → Y) : Expr A → Y
  | .var i => v i
  | .apply f t => d.func f (List.ofFn (fun i => TermEval d v (t i)))

theorem ultra_term {I : Type} {X : I → Type} (u : Ultrafilter I) (d : ∀ i, CountModel (X i))
    (v : A → (∀ i, X i)) (t : Expr A) :
    TermEval (UltraModel u d) (LiftPoint u ∘ v) t =
      LiftPoint u (fun i => TermEval (d i) (fun j => v j i) t) := by
  induction t with
  | var i => rfl
  | apply f args ih =>
    let a := fun j i => TermEval (d i) (fun z => v z i) (args j)
    have h := ultra_fun u d f (List.ofFn a)
    simp only [List.map_ofFn,Fiber] at h
    simp only [TermEval,ih]
    exact h

variable (D : Models T k len req) (u : Ultrafilter (Placement K Blocks))

def TermRows (t : Fin m → Expr (Fin k)) : RowMap D m :=
  fun a r i => TermEval (D a).model r (t i)

theorem lifted_terms (t : Fin m → Expr (Fin k)) (x : Blocks) :
    RowValues D u (TermRows D t) x =
      List.ofFn (fun i => TermEval (SequenceModel D u) (SequenceEntry D u x) (t i)) := by
  exact congrArg List.ofFn (funext fun i =>
    (ultra_term u (Factors D) (AtIndex D x) (t i)).symm)

theorem generated_term (j : ℕ) (t : Expr (Fin k)) :
    Generated D ∅ (fun w => TermEval (Factors D w) (fun i => AtIndex D (Early j) i w) t) := by
  induction t with
  | var i => exact fun _ _ init _ _ => init _ _
  | apply f args ih =>
    intro S sub init pt close
    let v := fun a w => TermEval (Factors D w) (fun i => AtIndex D (Early j) i w) (args a)
    have h : ∀ x ∈ List.ofFn v, x ∈ S := by
      intro x hx
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hx
      exact ih a S sub init pt close
    have r := close (.inl f) _ h
    simp only [Fiber,List.map_ofFn,Sum.elim_inl] at r
    simp only [TermEval]
    exact r

def AllTerms (m : ℕ) : Set (RowMap D m) := Set.range (TermRows D (m := m))

theorem term_hull : FirstHull D u (RowExtra D (AllTerms D)) = FirstHull D u ∅ := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x,?_,rfl⟩
    intro S sub init pt c
    apply hx S _ init pt c
    rintro _ ⟨_,_,⟨a,rfl⟩,j,i,rfl⟩
    exact generated_term D j (a i) S sub init pt c
  rintro ⟨x,hx,rfl⟩
  exact ⟨_,fun S _ => hx S (Set.empty_subset _),rfl⟩

theorem finite_satisfaction (law : IndexLaw u) (a : Fin m → Expr (Fin k))
    (b' : Fin b → Expr (Fin k)) {p q : ℕ} (lt : p < q)
    (v : List (Ambient D u)) (hv : ∀ x ∈ v, x ∈ FirstHull D u ∅) (φ : FormulaCode)
    (hit : CodeSat (SequenceModel D u) φ
      (v ++ List.ofFn (fun i => TermEval (SequenceModel D u) (SequenceEntry D u (Late p)) (a i)) ++
        List.ofFn (fun i => TermEval (SequenceModel D u) (SequenceEntry D u (Late q)) (b' i)))) :
    ∃ j, (∀ i, TermEval (SequenceModel D u) (SequenceEntry D u (Early j)) (a i) ∈ FirstHull D u ∅) ∧
      CodeSat (SequenceModel D u) φ
        (v ++ List.ofFn (fun i => TermEval (SequenceModel D u) (SequenceEntry D u (Early j)) (a i)) ++
          List.ofFn (fun i => TermEval (SequenceModel D u) (SequenceEntry D u (Late q)) (b' i))) := by
  have h := earlier_witness D law (AllTerms D) (f := TermRows D a) ⟨a,rfl⟩
    (TermRows D b') lt v
  simp only [term_hull,lifted_terms] at h
  obtain ⟨j,inside,e⟩ := h hv φ hit
  exact ⟨j,fun i => inside _ (List.mem_ofFn.mpr ⟨i,rfl⟩),e⟩

end SparseFO
