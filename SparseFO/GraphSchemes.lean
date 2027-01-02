module
public import SparseFO.TupleGrowth

@[expose] public section
open Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {P X : Type} {L : ℕ → Type} {n c k : ℕ} {K : Structures L}

/-- A copying transduction in tag-indexed form. Variables in each formula
range over origins. Copy tags index the formulas, so equality of origin is
ordinary equality. A mark on each copy uses a separate unary input name. -/
structure GraphScheme (L : ℕ → Type) (P : Type) (c : ℕ) where
  dom : Fin c → RealFO L P Unit
  edge : Fin c → Fin c → RealFO L P Bool

def ChosenDomain (T : GraphScheme L P c) (D : StructureOn L X) (M : P → Finset X)
    (x : Fin c × X) := RealSat D (T.dom x.1) M (fun _ => x.2)

def ChosenGraph (T : GraphScheme L P c) (D : StructureOn L X) (M : P → Finset X)
    (x y : Fin c × X) := x ≠ y ∧ ReadEdge D (T.edge x.1 y.1) M x.2 y.2 ∧
      ReadEdge D (T.edge y.1 x.1) M y.2 x.2

def TransducesGraph (K : Structures L) (T : GraphScheme L P c) (G : Fin n → Fin n → Prop) :=
  ∃ (X : Type) (_ : Finite X) (D : StructureOn L X), K X D ∧ ∃ (M : P → Finset X)
    (e : Fin n ≃ {x // ChosenDomain T D M x}),
      ∀ i j, ChosenGraph T D M (e i).val (e j).val ↔ G i j

def MonadicallyDependent (K : Structures L) :=
  ∀ c : ℕ, 0 < c → ∀ P : Type, [Finite P] → ∀ T : GraphScheme L P c,
    ∃ n, ∃ G : Fin n → Fin n → Prop, Simple G ∧ ¬ TransducesGraph K T G

def MarkDomain (φ : RealFO L P Bool) : GraphScheme L (Unit ⊕ P) 1 where
  dom _ := .mark (.inl ()) ()
  edge _ _ := .subst Sum.inr id φ

theorem domain_output (φ : RealFO L P Bool) {G : Fin n → Fin n → Prop} (s : Simple G)
    (h : GraphOutput K φ G) : TransducesGraph K (MarkDomain φ) G := by
  obtain ⟨X,fin,D,mem,M,f,inj,read⟩ := h
  let marks := StopMarks (univ.image f) M
  let put : Fin n → {x // ChosenDomain (MarkDomain φ) D marks x} :=
    fun i => ⟨(0,f i),show f i ∈ univ.image f from mem_image_of_mem _ (mem_univ _)⟩
  have bij : Function.Bijective put := by
    constructor
    · intro a b eq
      exact inj (congrArg (fun p => p.val.2) eq)
    rintro ⟨⟨l,x⟩,hx⟩
    change x ∈ univ.image f at hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨i,Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)⟩
  refine ⟨X,fin,D,mem,marks,Equiv.ofBijective put bij,fun i j => ?_⟩
  change ((0,f i) ≠ ((0 : Fin 1),f j) ∧ ReadEdge D φ M (f i) (f j) ∧
    ReadEdge D φ M (f j) (f i)) ↔ G i j
  rw [read,read]
  exact ⟨fun a => a.2.1,fun e => ⟨fun eq =>
    s.1 _ ((inj (congrArg Prod.snd eq)) ▸ e),e,s.2 _ _ e⟩⟩

theorem one_copy_dependent (h : MonadicallyDependent K) : OneCopyDependent K := by
  intro P fin φ
  let _ := Fintype.ofFinite P
  obtain ⟨n,G,s,no⟩ := h 1 Nat.one_pos _ (MarkDomain φ)
  exact ⟨n,G,s,fun a => no (domain_output φ s a)⟩

theorem tuple_code_growth [Finite P] (dep : MonadicallyDependent K)
    (φ : CodeFormula L P k) (pos : 0 < k) {ε : ℝ} (eps : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Type) [Finite X] (D : StructureOn L X), K X D →
      ∀ (M : P → Finset X) (A B : Finset X), DisjointCodes A B (IsCode D φ M) →
        (B.card : ℝ) ≤ C*(1+A.card : ℝ)^(1+ε) :=
  counting_by_tuple_codes (one_copy_dependent dep) φ pos eps

end
end SparseFO
