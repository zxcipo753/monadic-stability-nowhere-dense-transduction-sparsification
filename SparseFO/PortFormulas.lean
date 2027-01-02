module
public import SparseFO.WordFromWidth

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

inductive WordPaint (L : ℕ → Type) where
  | leaf
  | left
  | bit (j : L 0)
  | unary (j : L 1)
  | diag (j : L 2)
  | arc (j : L 2)

variable {L : ℕ → Type} {X W I : Type}

theorem paint_finite [Finite (L 0)] [Finite (L 1)] [Finite (L 2)] : Finite (WordPaint L) := by
  let f : Unit ⊕ Unit ⊕ L 0 ⊕ L 1 ⊕ L 2 ⊕ L 2 → WordPaint L :=
    Sum.elim (fun _ => .leaf) (Sum.elim (fun _ => .left) (Sum.elim WordPaint.bit
      (Sum.elim WordPaint.unary (Sum.elim WordPaint.diag WordPaint.arc))))
  apply Finite.of_surjective f
  intro i
  cases i with
  | leaf => exact ⟨.inl (),rfl⟩
  | left => exact ⟨.inr (.inl ()),rfl⟩
  | bit j => exact ⟨.inr (.inr (.inl j)),rfl⟩
  | unary j => exact ⟨.inr (.inr (.inr (.inl j))),rfl⟩
  | diag j => exact ⟨.inr (.inr (.inr (.inr (.inl j)))),rfl⟩
  | arc j => exact ⟨.inr (.inr (.inr (.inr (.inr j)))),rfl⟩

variable (D : StructureOn L X) (A : Tape X (L 2) W)

def PaintTest : WordPaint L → W → Prop
  | .leaf,w => ∃ x, A.loc x = w
  | .left,w => A.opening w
  | .bit j,_ => D 0 j Fin.elim0
  | .unary j,w => ∃ x, A.loc x = w ∧ D 1 j (fun _ => x)
  | .diag j,w => ∃ x, A.loc x = w ∧ PairTable D j x x
  | .arc j,w => A.ink j w

def PaintSet [Finite W] (b : WordPaint L) := (Set.toFinite {w | PaintTest D A b w}).toFinset

abbrev PaintedFO (L : ℕ → Type) (I : Type) := RealFO OrderedLang (WordPaint L) I

variable [Finite W]

def PaintedSat (r : PaintedFO L I) (f : I → W) :=
  RealSat (OrderedData A.edge A.before) r (PaintSet D A) f

theorem paint_mark (b : WordPaint L) (i : I) (v : I → W) :
    PaintedSat D A (.mark b i) v ↔ PaintTest D A b (v i) := Set.Finite.mem_toFinset _

def ClearPort {L : ℕ → Type} (o p : I) : PaintedFO L I :=
  .neg (.ex (I := Unit) (.conj (.mark .left (.inl ()))
    (.conj (OrdAtom true (.inr o) (.inl ())) (OrdAtom true (.inl ()) (.inr p)))))

theorem clear_port (o p : I) (f : I → W) :
    PaintedSat D A (ClearPort o p) f ↔
      ¬ ∃ r, A.opening r ∧ A.before (f o) r ∧ A.before r (f p) := by
  apply not_congr
  exact ⟨fun ⟨z,m,a⟩ => ⟨z (),(paint_mark (I := Unit ⊕ I) D A .left (.inl ()) (Sum.elim z f)).mp m,a⟩,
    fun ⟨z,m,a⟩ => ⟨Point z,(paint_mark (I := Unit ⊕ I) D A .left (.inl ()) (Sum.elim (Point z) f)).mpr m,a⟩⟩

def BelowTest {L : ℕ → Type} (p z : I) : PaintedFO L I :=
  let o : Bool ⊕ I := .inl false
  let c : Bool ⊕ I := .inl true
  .ex (.conj (.mark .left o) (.conj (OrdAtom false o c) (.conj (OrdAtom true o (.inr p))
    (.conj (ClearPort o (.inr p)) (.conj (OrdAtom true o (.inr z)) (OrdAtom true (.inr z) c))))))

theorem below_test (p z : I) (f : I → W) :
    PaintedSat D A (BelowTest p z) f ↔ BelowPort A (f p) (f z) := by
  constructor
  · rintro ⟨w,m,e,g,u,q⟩
    exact ⟨w false,w true,(paint_mark (I := Bool ⊕ I) D A .left (.inl false) (Sum.elim w f)).mp m,e,g,
      (clear_port (I := Bool ⊕ I) D A (.inl false) (.inr p) (Sum.elim w f)).mp u,q⟩
  rintro ⟨o,c,m,e,g,u,q⟩
  let w : Bool → W := fun b => if b then c else o
  exact ⟨w,(paint_mark (I := Bool ⊕ I) D A .left (.inl false) (Sum.elim w f)).mpr m,e,g,
    (clear_port (I := Bool ⊕ I) D A (.inl false) (.inr p) (Sum.elim w f)).mpr u,q⟩

def TapeArcTest (j : L 2) (x y : I) : PaintedFO L I :=
  let p : Bool ⊕ I := .inl false
  let q : Bool ⊕ I := .inl true
  .ex (.conj (.mark (.arc j) p) (.conj (OrdAtom false p q)
    (.conj (BelowTest p (.inr x)) (BelowTest q (.inr y)))))

theorem arc_formula (j : L 2) (x y : I) (v : I → X) :
    PaintedSat D A (TapeArcTest j x y) (A.loc ∘ v) ↔ TapeRead A j (v x) (v y) := by
  let f := A.loc ∘ v
  constructor
  · rintro ⟨w,m,e,r,s⟩
    exact ⟨w false,w true,(paint_mark (I := Bool ⊕ I) D A (.arc j) (.inl false) (Sum.elim w f)).mp m,e,
      (below_test (I := Bool ⊕ I) D A (.inl false) (.inr x) (Sum.elim w f)).mp r,
      (below_test (I := Bool ⊕ I) D A (.inl true) (.inr y) (Sum.elim w f)).mp s⟩
  rintro ⟨p,q,m,e,r,s⟩
  let w : Bool → W := fun b => if b then q else p
  exact ⟨w,(paint_mark (I := Bool ⊕ I) D A (.arc j) (.inl false) (Sum.elim w f)).mpr m,e,
    (below_test (I := Bool ⊕ I) D A (.inl false) (.inr x) (Sum.elim w f)).mpr r,
    (below_test (I := Bool ⊕ I) D A (.inl true) (.inr y) (Sum.elim w f)).mpr s⟩

end
end SparseFO
