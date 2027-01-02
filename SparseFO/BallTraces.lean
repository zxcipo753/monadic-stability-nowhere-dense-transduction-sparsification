module
public import SparseFO.BinarySyntax
public import SparseFO.DescriptionDisplay

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO

variable {X Y P : Type} {K : ∀ X : Type, (X → X → Prop) → Prop}

def GraphInputs (K : ∀ X : Type, (X → X → Prop) → Prop) : Structures GraphLang :=
  fun X D => ∃ G, K X G ∧ Simple G ∧ D = AdjacencyData G

def GraphWithMarks (K : ∀ X : Type, (X → X → Prop) → Prop) (P : Type) :
    Structures (ColorLang GraphLang P) := fun X D =>
  ∃ (G : X → X → Prop) (m : P → Finset X), K X G ∧ Simple G ∧ D = Colored (AdjacencyData G) (fun i => m i)

def GraphRowView (P : Type) : RowLanguage (ColorLang GraphLang P) P Unit where
  distinguished := .neg (.eq () ())
  edge := .atom (k := 2) (.inl (0,1)) (Fin.cases (.inl ()) (fun _ => .inr ()))
  unary j := .atom (k := 1) (.inr (j,0)) (fun _ => ())
  binary _ := .atom (k := 2) (.inl (0,1)) (Fin.cases (.inl ()) (fun _ => .inr ()))

theorem graph_singletons (nd : NowhereDense K) : SingletonBounds (GraphInputs K) := by
  intro P _ f
  let s := GraphRowView P
  let H := GraphWithMarks K P
  have ok : ∀ X D, H X D → SupportedFacts s D := by
    rintro X _ ⟨G,m,_,simple,rfl⟩
    exact ⟨simple,fun _ _ _ g => Or.inr (Or.inl g)⟩
  have empty : ∀ X D, H X D → SectionSet s D = ∅ := by
    intro X D _
    exact Set.eq_empty_of_forall_notMem fun _ h => h rfl
  have small : ∀ r, ∃ b, ∀ X D, H X D → ¬ CliqueMinor (AtPair D s.edge) r b := by
    intro r
    obtain ⟨b,t⟩ := nd r
    refine ⟨b,?_⟩
    rintro X _ ⟨G,m,g,_,rfl⟩
    exact t _ _ g
  let slots : Fin 1 ⊕ Fin 1 → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  obtain ⟨p,g⟩ := binary_syntax f id slots
  obtain ⟨n,ban⟩ := empty_section s H ok empty small p
  refine ⟨n,?_⟩
  rintro X _ ⟨G,k,simple,rfl⟩ m ⟨a,b,lad⟩
  let d := Colored (AdjacencyData G) (fun i => (m i : Set X))
  apply ban X d ⟨G,m,k,simple,rfl⟩
  refine ⟨fun i => a i 0,fun j => b j 0,fun i j => ?_⟩
  let v : Fin 2 → X := Fin.cons (a i 0) (Fin.cons (b j 0) Fin.elim0)
  have e : v ∘ slots = Sum.elim (a i) (b j) := by
    funext z
    rcases z with t|t <;> rw [Subsingleton.elim t 0] <;> rfl
  have t := g X G m v
  rw [e] at t
  exact t.trans (lad i j)

def BallTest : ℕ → Bare GraphLang TwoRoles
  | 0 => .eq (.inl ()) (.inr ())
  | r+1 => .neg (.conj (.neg (BallTest r)) (.neg (.ex (I := Unit)
      (.conj (EdgeInstance (BallTest r) (.inr (.inl ())) (.inl ()))
        (.atom (k := 2) (0,1) (Fin.cases (.inl ()) (fun _ => .inr (.inr ()))))))))

theorem ball_test (G : X → X → Prop) (r : ℕ) (x y : X) :
    AtPair (AdjacencyData G) (BallTest r) x y ↔ Within G (fun _ => True) x r y := by
  induction r generalizing y with
  | zero => exact (and_iff_right trivial).symm
  | succ r ih =>
    let D := AdjacencyData G
    have e (v : Unit → X) :
        RealSat D (EdgeInstance (BallTest r) (.inr (.inl ())) (.inl ())) (fun _ => ∅)
          (Sum.elim v (AtTwo x y)) ↔ Within G (fun _ => True) x r (v ()) := by
      rw [show (fun _ : Empty => (∅ : Finset X)) = Empty.elim by funext j; exact j.elim]
      exact (edge_instance _ _ _ _ _).trans (ih (v ()))
    rw [Within]
    change (¬ ((¬ AtPair D (BallTest r) x y) ∧ ¬ ∃ v : Unit → X,
      RealSat D (EdgeInstance (BallTest r) (.inr (.inl ())) (.inl ())) (fun _ => ∅)
        (Sum.elim v (AtTwo x y)) ∧ G (v ()) y)) ↔ _
    rw [← not_or,not_not]
    refine or_congr (ih y) (Iff.trans ?_ (and_iff_right trivial).symm)
    exact ⟨fun ⟨v,h,g⟩ => ⟨_,(e v).mp h,g⟩,fun ⟨z,h,g⟩ => ⟨Point z,(e _).mpr h,g⟩⟩

def SubgraphFamily (K : ∀ X : Type, (X → X → Prop) → Prop) :=
  fun (X : Type) (G : X → X → Prop) => ∃ (Y : Type) (E : Y → Y → Prop) (f : X ↪ Y),
    K Y E ∧ ∀ x y, G x y → E (f x) (f y)

theorem subgraph_sparse (nd : NowhereDense K) : NowhereDense (SubgraphFamily K) := by
  intro r
  obtain ⟨n,h⟩ := nd r
  refine ⟨n,?_⟩
  rintro X G ⟨Y,E,f,k,edge⟩ ⟨S,c,cen,dis,walk,meet⟩
  apply h _ _ k
  refine ⟨fun i => PartImage f (S i),f ∘ c,fun i => ⟨_,cen i,rfl⟩,?_,?_,?_⟩
  · rintro i j _ ⟨u,a,rfl⟩ ⟨v,b,e⟩
    exact dis i j u a (f.injective e ▸ b)
  · rintro i _ ⟨x,hx,rfl⟩
    exact project_walk f (fun _ _ t => Or.inr (edge _ _ t)) (walk i x hx)
  intro i j ne
  obtain ⟨x,y,a,b,g⟩ := meet i j ne
  exact ⟨_,_,⟨_,a,rfl⟩,⟨_,b,rfl⟩,edge x y g⟩

theorem ball_traces (nd : NowhereDense K) (r : ℕ) {ε : ℝ} (eps : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (X : Type) [Finite X] (G : X → X → Prop), SubgraphFamily K X G →
      Simple G → ∀ A C : Finset X, A.Nonempty →
        ((C.image (TraceAt (fun x => Within G (fun _ => True) x r) A)).card : ℝ)
          ≤ c * (1 + A.card : ℝ)^(1+ε) := by
  obtain ⟨c,nn,b⟩ := stable_traces (graph_singletons (subgraph_sparse nd)) (BallTest r) eps
  refine ⟨c,nn,?_⟩
  intro X inst G mem s A C ne
  have eq : AtPair (AdjacencyData G) (BallTest r) = fun x => Within G (fun _ => True) x r :=
    funext fun x => funext fun y => propext (ball_test G r x y)
  rw [← eq]
  exact b X _ ⟨G,mem,s,rfl⟩ A C ne

end SparseFO
