module
public import SparseFO.ChainBlocks

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {P : Type} {n : ℕ}

def IsHere (i : Fin n) : ChainTest P n := .neg (.mark none i)

theorem is_here (i : Fin n) (S : ChainSum) (M : P → Finset (BlockPoint S)) (v) (x) :
    SlotTruth S M x (IsHere i) v ↔ (v i).1 = x := by
  simp only [SlotTruth,IsHere,RealSat,comp_apply,SlotMarks,mem_singleton,active_slot]

theorem block_equality (i j : Fin n) : Factored (P := P) (.eq i j) := by
  apply factor_single _ (.conj (IsHere i) (.eq i j))
  intro S M v
  constructor
  · rintro ⟨x,u,e⟩
    exact slot_injective S ((active_slot S _ _).mpr ((is_here _ _ _ _ _).mp u)) e
  intro e
  change v i = v j at e
  exact ⟨_,(is_here _ _ _ _ _).mpr rfl,congrArg (LocalSlot S (v i).1) e⟩

theorem block_unary (a : P) (i : Fin n) : Factored (.unary a i) := by
  apply factor_single _ (.mark (some (some a)) i)
  intro S M v
  exact ⟨fun ⟨x,h⟩ => ((marked_slot S x (v i) M a).mp h).2,
    fun h => ⟨_,(marked_slot S _ (v i) M a).mpr ⟨rfl,h⟩⟩⟩

def TwoFlags (b : Bool) {A : Type} (s t : A) : RealFO OrderedLang A Empty :=
  .ex (I := Bool) (.conj (.mark s (.inl false))
    (.conj (.mark t (.inl true)) (OrdAtom b (.inl false) (.inl true))))

theorem two_flags (b : Bool) {A : Type} (s t : A) (S : ChainSum)
    (M : P → Finset (BlockPoint S)) (v) (p : A → ChainTest P n) :
    RealSat (OrderedData S.edge S.order) (TwoFlags b s t) (SlotColors S M p v) Empty.elim ↔
    ∃ x y, SlotTruth S M x (p s) v ∧ SlotTruth S M y (p t) v ∧
      JointGraphTable S.edge S.order b x y :=
  ⟨fun ⟨u,h,g,w⟩ => ⟨u false,u true,(slot_color _ _ _ _ _ _).mp h,
    (slot_color _ _ _ _ _ _).mp g,w⟩,fun ⟨x,y,h,g,w⟩ =>
    ⟨EndPair x y,(slot_color _ _ _ _ _ _).mpr h,(slot_color _ _ _ _ _ _).mpr g,w⟩⟩

theorem block_edges (i j : Fin n) : Factored (P := P) (.binary false i j) := by
  let f : Bool → ChainTest P n := fun b => .mark (some none) (if b then j else i)
  refine ⟨_,inferInstance,f,TwoFlags false false true,fun S M v => ?_⟩
  rw [two_flags]
  change (∃ x y, LocalSlot S x (v i) ∈ SlotMarks S M x (some none) ∧
    LocalSlot S y (v j) ∈ SlotMarks S M y (some none) ∧ S.edge x y) ↔ BlockGraph S (v i) (v j)
  simp only [center_slot,BlockGraph]
  constructor
  · rintro ⟨_,_,⟨rfl,a⟩,⟨rfl,b⟩,t⟩
    exact ⟨a,b,t⟩
  exact fun ⟨a,b,t⟩ => ⟨_,_,⟨rfl,a⟩,⟨rfl,b⟩,t⟩

def InsideLine (i j : Fin n) : ChainTest P n :=
  .conj (IsHere i) (.conj (IsHere j) (.atom (k := 2) (0,1) (Fin.cases i (fun _ => j))))

theorem inside_line (i j : Fin n) (S : ChainSum) (M : P → Finset (BlockPoint S)) (v) :
    (∃ x, SlotTruth S M x (InsideLine i j) v) ↔
      (v i).1 = (v j).1 ∧ (v i).2.val < (v j).2.val := by
  have same (x : S.base) (y : BlockPoint S) (e : y.1 = x) :
      (LocalSlot S x y).val = y.2.val + 1 := by subst x; rw [own_slot]; rfl
  constructor
  · rintro ⟨x,a,b,g⟩
    have e := (is_here i S M v x).mp a
    have t := (is_here j S M v x).mp b
    change (LocalSlot S x (v i)).val < (LocalSlot S x (v j)).val at g
    rw [same _ _ e,same _ _ t] at g
    exact ⟨e.trans t.symm,Nat.lt_of_succ_lt_succ g⟩
  rintro ⟨e,t⟩
  refine ⟨_,(is_here i S M v _).mpr e,(is_here j S M v _).mpr rfl,?_⟩
  change (LocalSlot S (v j).1 (v i)).val < (LocalSlot S (v j).1 (v j)).val
  rw [same _ _ e,same _ _ rfl]
  exact Nat.succ_lt_succ t

theorem block_order (i j : Fin n) : Factored (P := P) (.binary true i j) := by
  let f : Option Bool → ChainTest P n :=
    fun a => a.elim (InsideLine i j) fun b => IsHere (if b then j else i)
  let a := TwoFlags true (some false) (some true)
  let b : RealFO OrderedLang (Option Bool) Empty := .ex (I := Unit) (.mark none (.inl ()))
  refine ⟨_,inferInstance,f,.neg (.conj (.neg a) (.neg b)),fun S M v => ?_⟩
  have c : RealSat (OrderedData S.edge S.order) a (SlotColors S M f v) Empty.elim ↔
      S.order (v i).1 (v j).1 := by
    rw [two_flags]
    change (∃ x y, SlotTruth S M x (IsHere i) v ∧ SlotTruth S M y (IsHere j) v ∧ S.order x y) ↔ _
    simp [is_here]
  have l : RealSat (OrderedData S.edge S.order) b (SlotColors S M f v) Empty.elim ↔
      (v i).1 = (v j).1 ∧ (v i).2.val < (v j).2.val := by
    rw [← inside_line i j S M v]
    exact ⟨fun ⟨u,h⟩ => ⟨u (),(slot_color S M f v none _).mp h⟩,
      fun ⟨x,h⟩ => ⟨Point x,(slot_color S M f v none _).mpr h⟩⟩
  simp only [RealSat,c,l]
  rw [← not_or,not_not]
  exact Iff.rfl

end
end SparseFO
