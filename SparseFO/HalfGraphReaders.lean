module
public import SparseFO.PrivateReaders

@[expose] public section
open Function
open scoped Classical
namespace SparseFO
noncomputable section

variable (S : ChainSum)

abbrev TwoSides := Fin 2
def SideValid (a : TwoSides) (x : BlockPoint S) := a = 0 ∨ ¬ IsCenter S x
abbrev SidePoint := {z : TwoSides × BlockPoint S // SideValid S z.1 z.2}

def SideArc (a b : TwoSides) (x y : BlockPoint S) :=
  a = 0 ∧ b = 1 ∧ ¬ IsCenter S x ∧ (x = y ∨ FiberLT S x y)

def PrivateEdge (x y : SidePoint S) :=
  BlockGraph S x.val.2 y.val.2 ∨ Owns S x.val.2 y.val.2 ∨ Owns S y.val.2 x.val.2 ∨
    SideArc S x.val.1 y.val.1 x.val.2 y.val.2 ∨ SideArc S y.val.1 x.val.1 y.val.2 x.val.2

theorem private_simple (h : Simple S.edge) : Simple (PrivateEdge S) := by
  constructor
  · intro x
    have z : ¬ Owns S x.val.2 x.val.2 := fun t => t.2.1 t.1
    have a : ¬ SideArc S x.val.1 x.val.1 x.val.2 x.val.2 :=
      fun t => (by decide : (0 : Fin 2) ≠ 1) (t.1.symm.trans t.2.1)
    exact fun e => e.elim (fun b => h.1 _ b.2.2)
      (fun g => g.elim z (fun t => t.elim z (fun u => u.elim a a)))
  intro x y e
  have s : BlockGraph S x.val.2 y.val.2 → BlockGraph S y.val.2 x.val.2 :=
    fun t => ⟨t.2.1,t.1,h.2 _ _ t.2.2⟩
  unfold PrivateEdge at *
  tauto

def EitherRead {I : Type} (p q : RealFO OrderedLang Unit I) : RealFO OrderedLang Unit I :=
  .neg (.conj (.neg p) (.neg q))

theorem either_read {I : Type} (p q : RealFO OrderedLang Unit I) (v : I → BlockPoint S) :
    SumRead S (EitherRead p q) v ↔ SumRead S p v ∨ SumRead S q v :=
  by simp only [SumRead,EitherRead,RealSat,← not_or,not_not]

def ArcTest {I : Type} (a b : TwoSides) (i j : I) : RealFO OrderedLang Unit I :=
  if a = 0 ∧ b = 1 then .conj (.neg (CenterMark i)) (EitherRead (.eq i j) (FiberTest i j))
  else .neg (.eq i i)

theorem arc_test {I : Type} (h : ForestOrder S.order) (a b : TwoSides) (i j : I)
    (v : I → BlockPoint S) : SumRead S (ArcTest a b i j) v ↔ SideArc S a b (v i) (v j) := by
  rw [ArcTest]
  split
  · rename_i g
    rw [SideArc,and_iff_right g.1,and_iff_right g.2]
    exact and_congr (not_congr (center_mark _ _ _)) ((either_read S _ _ v).trans
      (or_congr Iff.rfl (read_fiber _ h _ _ _)))
  rename_i g
  exact iff_of_false (fun t => t rfl) (fun t => g ⟨t.1,t.2.1⟩)

def GraphPrivateDecoder : OrderedScheme EdgeOnly Unit 2 where
  domain a := if a = 0 then .eq () () else .neg (CenterMark ())
  rel
    | _,.edge,t => EitherRead (OrdAtom false 0 1) (EitherRead (OwnTest 0 1)
      (EitherRead (OwnTest 1 0) (EitherRead (ArcTest (t 0) (t 1) 0 1)
        (ArcTest (t 1) (t 0) 1 0))))

theorem private_graph_output (h : ForestOrder S.order) :
    OrderedOutput GraphPrivateDecoder (BlockGraph S) (BlockLine S) (SingleEdge (PrivateEdge S)) := by
  refine ⟨CenterPalette S,Subtype.val,Subtype.val_injective,?_,?_⟩
  · intro a y
    have eq : SumRead S (GraphPrivateDecoder.domain a) (Point y) ↔ SideValid S a y := by
      simp only [GraphPrivateDecoder,SideValid]
      split
      · rename_i g
        exact iff_of_true rfl (.inl g)
      rename_i g
      rw [or_iff_right g]
      exact not_congr (center_mark _ _ _)
    exact eq.trans ⟨fun g => ⟨⟨_,g⟩,rfl⟩,by rintro ⟨z,e⟩; exact
      (show SideValid S (a,y).1 (a,y).2 from e ▸ z.property)⟩
  intro n j v
  cases j
  let w := Prod.snd ∘ Subtype.val ∘ v
  exact (either_read S _ _ w).trans (or_congr Iff.rfl
    ((either_read S _ _ w).trans (or_congr (read_owner S h _ _ w)
      ((either_read S _ _ w).trans (or_congr (read_owner S h _ _ w)
        ((either_read S _ _ w).trans (or_congr
          (arc_test S h _ _ _ _ w) (arc_test S h _ _ _ _ w))))))))

end
end SparseFO
