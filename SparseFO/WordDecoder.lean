module
public import SparseFO.PortFormulas

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {X W : Type} {D : StructureOn L X} {A : Tape X (L 2) W}
  [Finite W]

def WordPair (j : L 2) : PaintedFO L (Fin 2) :=
  .conj (.neg (.conj (.eq 0 1) (.neg (.mark (.diag j) 0))))
    (.neg (.conj (.neg (.eq 0 1)) (.neg (TapeArcTest j 0 1))))

def WordScheme (L : ℕ → Type) : OrderedScheme L (WordPaint L) 1 where
  domain _ := .mark .leaf ()
  rel
    | 0,j,_ => .ex (I := Unit) (.mark (.bit j) (.inl ()))
    | 1,j,_ => .mark (.unary j) 0
    | 2,j,_ => WordPair j
    | _+3,_,_ => .eq 0 0

theorem read_pair (h : Injective A.loc)
    (g : ∀ i x y, x ≠ y → (TapeRead A i x y ↔ PairTable D i x y))
    (j : L 2) (v : Fin 2 → X) : PaintedSat D A (WordPair j) (A.loc ∘ v) ↔ D 2 j v := by
  have diag : PaintedSat D A (.mark (.diag j) 0) (A.loc ∘ v) ↔ PairTable D j (v 0) (v 0) := by
    rw [paint_mark]
    exact ⟨fun ⟨_,l,t⟩ => h l ▸ t,fun m => ⟨_,rfl,m⟩⟩
  have full : PairTable D j (v 0) (v 1) = D 2 j v := by
    unfold PairTable
    congr 1
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ i => rw [Subsingleton.elim i 0]; rfl
  rw [← full]
  change (¬ (A.loc (v 0) = A.loc (v 1) ∧ ¬ PaintedSat D A (.mark (.diag j) 0) (A.loc ∘ v))) ∧
    (¬ (¬ A.loc (v 0) = A.loc (v 1) ∧ ¬ PaintedSat D A (TapeArcTest j 0 1) (A.loc ∘ v))) ↔ _
  rw [diag,arc_formula,h.eq_iff]
  by_cases eq : v 0 = v 1
  · simp [eq]
  simp [eq,g _ _ _ eq]

theorem word_output [Nonempty W] (arity : ∀ n, L n → n ≤ 2) (h : Injective A.loc)
    (g : ∀ i x y, x ≠ y → (TapeRead A i x y ↔ PairTable D i x y)) :
    OrderedOutput (WordScheme L) A.edge A.before D := by
  refine ⟨PaintSet D A,fun x => (0,A.loc x),fun _ _ e => h (congrArg Prod.snd e),?_,?_⟩
  · intro i w
    refine (paint_mark D A .leaf () (Point w)).trans ?_
    exact ⟨fun ⟨x,e⟩ => ⟨x,Prod.ext (Subsingleton.elim _ _) e⟩,
      fun ⟨x,e⟩ => ⟨x,congrArg Prod.snd e⟩⟩
  intro n j v
  have := arity n j
  match n with
  | 0 =>
    have m (u : Unit → W) : PaintedSat D A (.mark (.bit j) (Sum.inl ()))
        (Sum.elim u (A.loc ∘ v)) ↔ D 0 j v := by
      rw [paint_mark]
      change D 0 j Fin.elim0 ↔ _
      rw [Subsingleton.elim v Fin.elim0]
    exact ⟨fun ⟨u,t⟩ => (m u).mp t,fun t => ⟨Point Classical.ofNonempty,(m _).mpr t⟩⟩
  | 1 =>
    have z : D 1 j (fun _ => v 0) ↔ D 1 j v := by
      rw [show (fun _ : Fin 1 => v 0) = v by funext i; rw [Subsingleton.elim i 0]]
    refine (paint_mark D A (.unary j) (0 : Fin 1) (A.loc ∘ v)).trans (Iff.trans ?_ z)
    exact ⟨fun ⟨_,m,t⟩ => h m ▸ t,fun t => ⟨_,rfl,t⟩⟩
  | 2 => exact read_pair h g j v
  | _+3 => omega

theorem finite_arity (L : ℕ → Type) [Finite (Σ n, L n)] (n : ℕ) : Finite (L n) :=
  Finite.of_injective (fun i => (⟨n,i⟩ : Σ n, L n)) (fun _ _ e => by cases e; rfl)

theorem width_matching [Finite (Σ n, L n)] {K : Structures L}
    (arity : ∀ n, L n → n ≤ 2) (h : BoundedTwinWidth K) : LinearMatchingCover K := by
  obtain ⟨d,r⟩ := h
  have := finite_arity L 0
  have := finite_arity L 1
  have := finite_arity L 2
  let H : GraphOrderClass := fun W E O => Finite W ∧ StrictLine O ∧ IsMatchingGraph E ∧
    TwinWidthLE (JointGraphTable E O) (StampWidth d)
  refine ⟨H,StampWidth d,⟨1,Nat.one_pos,WordPaint L,paint_finite,WordScheme L,?_⟩,fun _ _ _ m => m⟩
  intro X D m
  obtain ⟨W,f,p,A,o,e,g,u,v⟩ := tape_word (r _ _ m)
  exact ⟨W,A.edge,A.before,⟨f,o,e,g⟩,word_output arity u v⟩

/-- The four conditions of the linear order theorem, in the order of the statement. -/
theorem linear_orders [Finite (Σ n, L n)] {K : Structures L}
    (fin : ∀ X D, K X D → Finite X) (arity : ∀ n, L n → n ≤ 2) :
    (BoundedTwinWidth K ↔ JointLines K) ∧
    (JointLines K ↔ LinearMatchingCover K) ∧
    (LinearMatchingCover K ↔ LinearCover K) := by
  have := finite_arity L 2
  exact ⟨binary_order_iff fin arity,
    ⟨fun m => width_matching arity (lines_width fin m),matching_lines⟩,
    ⟨linear_matching_cover fin,fun m => width_matching arity (lines_width fin (cover_lines m))⟩⟩

end
end SparseFO
