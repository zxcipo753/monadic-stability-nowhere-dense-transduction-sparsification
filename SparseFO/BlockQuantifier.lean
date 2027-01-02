module
public import SparseFO.BlockAtoms

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {P A : Type} [Finite A] {n : ℕ}

def NewPoint (f : ChainTest P (n+1)) : RealFO GraphLang (BlockPalette P) (Unit ⊕ Fin n) :=
  .subst id (Fin.cases (.inl ()) Sum.inr) f

def NewTests (f : A → ChainTest P (n+1)) : A ⊕ (A → Prop) → ChainTest P n
  | .inl i => .ex (I := Unit) (.conj (.mark none (.inl ())) (NewPoint (f i)))
  | .inr b => .ex (I := Unit) (.conj (.neg (.mark none (.inl ())))
    (.allOf (fun i => if b i then NewPoint (f i) else .neg (NewPoint (f i)))))

def PaintOne (b : A → Prop) (i : A) : RealFO OrderedLang (A ⊕ (A → Prop)) (Unit ⊕ Unit) :=
  IfTest (.eq (.inl ()) (.inr ())) (BitTest (b i)) (.mark (.inl i) (.inl ()))

def ExtendTest (g : RealFO OrderedLang A Empty) :
    RealFO OrderedLang (A ⊕ (A → Prop)) Empty :=
  .neg (.allOf (fun b : A → Prop => .neg (.ex (I := Unit) (.conj (.mark (.inr b) (.inl ()))
    (.subst id Sum.inl (FreshPaint g (PaintOne b)))))))

variable (S : ChainSum) (M : P → Finset (BlockPoint S)) (v : Fin n → BlockPoint S)
    (f : A → ChainTest P (n+1))

theorem slot_cons (x : S.base) (p : ChainTest P (n+1)) (z : Unit → ChainSlot S x)
    (w : BlockPoint S) (e : z () = LocalSlot S x w) :
    RealSat (SlotData S x) (NewPoint p) (SlotMarks S M x)
      (Sum.elim z (LocalSlot S x ∘ v)) ↔ SlotTruth S M x p (Fin.cons w v) := by
  have g : Sum.elim z (LocalSlot S x ∘ v) ∘ (Fin.cases (.inl ()) Sum.inr : Fin (n+1) → _) =
      LocalSlot S x ∘ Fin.cons w v := by
    funext i; cases i using Fin.cases <;> simp [e]
  rw [NewPoint,RealSat,comp_id,g]
  exact Iff.rfl

omit [Finite A] in
theorem absent_slot (x : S.base) (p : ChainTest P (n+1)) (w : BlockPoint S)
    (e : w.1 ≠ x) :
    SlotTruth S M x (.ex (I := Unit) (.conj (.mark none (.inl ())) (NewPoint p))) v ↔
      SlotTruth S M x p (Fin.cons w v) := by
  have a : LocalSlot S x w = 0 := not_not.mp (mt (active_slot S x w).mp e)
  exact ⟨fun ⟨z,h,t⟩ => (slot_cons S M v x p z w ((mem_singleton.mp h).trans a.symm)).mp t,
    fun t => ⟨Point 0,mem_singleton_self _,(slot_cons S M v x p _ w a.symm).mpr t⟩⟩

def ExtensionBits (w : BlockPoint S) (i : A) := SlotTruth S M w.1 (f i) (Fin.cons w v)

theorem present_slot (x : S.base) (b : A → Prop) :
    x ∈ SlotColors S M (NewTests f) v (.inr b) ↔
    ∃ w : BlockPoint S, w.1 = x ∧ ExtensionBits S M v f w = b := by
  rw [slot_color]
  have step (w : BlockPoint S) (z : Unit → ChainSlot S w.1)
      (e : z () = LocalSlot S w.1 w) :
      (∀ i, RealSat (SlotData S w.1) (if b i then NewPoint (f i) else .neg (NewPoint (f i)))
        (SlotMarks S M w.1) (Sum.elim z (LocalSlot S w.1 ∘ v))) ↔ ExtensionBits S M v f w = b := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    have u := slot_cons S M v w.1 (f i) z w e
    by_cases h : b i <;> simp [h,RealSat,u,ExtensionBits]
  constructor
  · rintro ⟨z,a,t⟩
    have ne : z () ≠ 0 := fun g => a (mem_singleton.mpr g)
    let w : BlockPoint S := ⟨x,(z ()).pred ne⟩
    have e : z () = LocalSlot S w.1 w := by rw [own_slot]; exact (Fin.succ_pred _ ne).symm
    exact ⟨w,rfl,(step w z e).mp t⟩
  rintro ⟨w,rfl,h⟩
  exact ⟨Point (LocalSlot S w.1 w),fun t => (active_slot S _ w).mpr rfl (mem_singleton.mp t),
    (step w _ rfl).mpr h⟩

theorem repaint_slot (w : BlockPoint S) (g : RealFO OrderedLang A Empty) :
    RealSat (OrderedData S.edge S.order)
      (FreshPaint g (PaintOne (ExtensionBits S M v f w))) (SlotColors S M (NewTests f) v)
      (Point w.1) ↔ RealSat (OrderedData S.edge S.order) g
      (SlotColors S M f (Fin.cons w v)) Empty.elim := by
  apply fresh_paint
  intro i x
  rw [PaintOne,if_test,bit_test,slot_color]
  change (if x = w.1 then _ else x ∈ SlotColors S M (NewTests f) v (.inl i)) ↔ _
  by_cases e : x = w.1
  · subst x; rw [ite_eq_left rfl]; exact Iff.rfl
  rw [ite_eq_right e,slot_color]
  exact absent_slot S M v x (f i) w (Ne.symm e)

theorem factor_quantifier {p : Sentence P Bool Empty (n+1)} (h : Factored p) :
    Factored (.ex p) := by
  obtain ⟨I,t,u,g,r⟩ := h
  refine ⟨_,inferInstance,NewTests u,ExtendTest g,fun S M v => ?_⟩
  simp only [ExtendTest,RealSat,not_forall,not_not,Sum.elim_inl,comp_id,Sat]
  constructor
  · rintro ⟨b,a,z,q⟩
    obtain ⟨w,e,rfl⟩ := (present_slot S M v u (a ()) b).mp z
    have eq : Sum.elim a (Empty.elim : Empty → S.base) ∘ Sum.inl = Point w.1 :=
      funext fun j => by cases j; exact e.symm
    rw [eq] at q
    exact ⟨w,(r _ _ _).mp ((repaint_slot S M v u w g).mp q)⟩
  rintro ⟨w,q⟩
  exact ⟨_,Point w.1,(present_slot S M v u _ _).mpr ⟨w,rfl,rfl⟩,
    (repaint_slot S M v u w g).mpr ((r _ _ _).mpr q)⟩

theorem chain_factor (p : Sentence P Bool Empty n) : Factored p := by
  induction p with
  | eq i j => exact block_equality i j
  | unary a i => exact block_unary a i
  | binary b i j => cases b; exact block_edges i j; exact block_order i j
  | bit z => exact z.elim
  | neg _ ih =>
    obtain ⟨I,t,u,g,r⟩ := ih
    exact ⟨I,t,u,.neg g,fun S M v => not_congr (r S M v)⟩
  | conj _ _ ih jh =>
    obtain ⟨I,t,u,g,r⟩ := ih
    obtain ⟨J,w,a,b,y⟩ := jh
    exact ⟨I ⊕ J,inferInstance,Sum.elim u a,.conj (.subst Sum.inl id g) (.subst Sum.inr id b),
      fun S M v => and_congr (r S M v) (y S M v)⟩
  | ex _ ih => exact factor_quantifier ih

end
end SparseFO
