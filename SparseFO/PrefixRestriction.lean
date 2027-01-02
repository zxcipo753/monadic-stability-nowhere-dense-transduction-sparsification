module
public import SparseFO.PrefixEvaluation

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {P V X Y : Type} {K : Structures L}

def PiecesOf (K : Structures L) : Structures L :=
  fun X D => ∃ (Y : Type) (E : StructureOn L Y) (f : X ↪ Y), K Y E ∧
    ∀ k r v, E k r (f ∘ v) ↔ D k r v

def inPiece : {P V : Type} → RealFO L P V → RealFO L (Option P) V
  | _,_,.eq i j => .eq i j
  | _,_,.atom r v => .atom r v
  | _,_,.mark j i => .mark (some j) i
  | _,_,.neg f => .neg (inPiece f)
  | _,_,.conj f g => .conj (inPiece f) (inPiece g)
  | _,_,@RealFO.allOf _ _ _ _ _ f => .allOf fun i => inPiece (f i)
  | _,_,@RealFO.ex _ _ _ I _ f =>
    .ex (.conj (.allOf fun i : I => .mark none (.inl i)) (inPiece f))
  | _,_,.subst g h f => .subst (Option.map g) h (inPiece f)

def pieceMarks [Fintype X] (f : X ↪ Y) (M : P → Finset X) : Option P → Finset Y
  | none => univ.map f
  | some j => (M j).map f

theorem on_piece [Fintype X] (D : StructureOn L X) (E : StructureOn L Y) (f : X ↪ Y)
    (h : ∀ k r v, E k r (f ∘ v) ↔ D k r v)
    (p : RealFO L P V) (M : P → Finset X) (v : V → X) :
    RealSat E (inPiece p) (pieceMarks f M) (f ∘ v) ↔ RealSat D p M v := by
  induction p with
  | eq => exact f.injective.eq_iff
  | atom r u => exact h _ _ (v ∘ u)
  | mark => simp [inPiece,RealSat,pieceMarks]
  | neg p ih => exact not_congr (ih M v)
  | conj p q ih jh => exact and_congr (ih M v) (jh M v)
  | allOf p ih => exact forall_congr' fun i => ih i M v
  | subst g u p ih =>
    have e : pieceMarks f M ∘ Option.map g = pieceMarks f (M ∘ g) := by
      funext j; cases j <;> rfl
    rw [inPiece,RealSat,e]
    exact ih (M ∘ g) (v ∘ u)
  | @ex _ _ I _ p ih =>
    have t (x : I → X) : Sum.elim (f ∘ x) (f ∘ v) = f ∘ Sum.elim x v := by
      funext i; cases i <;> rfl
    simp only [inPiece,RealSat,Sum.elim_inl,pieceMarks,mem_map,mem_univ,true_and]
    constructor
    · rintro ⟨a,u,r⟩
      choose b w using u
      have s : f ∘ b = a := funext w
      rw [← s,t] at r
      exact ⟨b,(ih _ _).mp r⟩
    rintro ⟨b,r⟩
    exact ⟨f ∘ b,fun i => ⟨b i,rfl⟩,by rw [t]; exact (ih _ _).mpr r⟩

theorem pieces_finite (fin : ∀ X D, K X D → Finite X) (X) (D) (m : PiecesOf K X D) : Finite X := by
  obtain ⟨Y,E,f,g,_⟩ := m
  let _ := fin Y E g
  exact Finite.of_injective f f.injective

theorem pieces_stable (fin : ∀ X D, K X D → Finite X) (lo : SingletonBounds K) :
    SingletonBounds (PiecesOf K) := by
  intro P _ p
  obtain ⟨n,h⟩ := lo _ (inPiece p)
  refine ⟨n,?_⟩
  intro X D m M t
  let _ := pieces_finite fin X D m
  let _ := Fintype.ofFinite X
  obtain ⟨Y,E,f,g,b⟩ := m
  obtain ⟨a,c,q⟩ := t
  apply h _ _ g (pieceMarks f M)
  refine ⟨fun i => f ∘ a i,fun i => f ∘ c i,?_⟩
  intro i j
  have u : Sum.elim (f ∘ a i) (f ∘ c j) = f ∘ Sum.elim (a i) (c j) := by
    funext z; cases z <;> rfl
  rw [Evaluate,u,on_piece D _ f b]
  exact q i j

theorem reduct_piece {D : StructureOn L (Option X)} (m : K _ D) :
    PiecesOf K X (prefixReduct D) :=
  ⟨_,D,⟨some,Option.some_injective X⟩,m,fun _ _ _ => Iff.rfl⟩

end
end SparseFO
