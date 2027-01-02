module
public import SparseFO.WordDependence
public import SparseFO.HomogeneousBoard

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {A P X : Type}

def Duo (x y : X) : Fin 2 → X := Fin.cons x (Fin.cons y Fin.elim0)
def SelectDuo : Fin 2 → Fin 1 ⊕ Fin 1 := Duo (.inl 0) (.inr 0)

theorem map_duo {Y : Type} (g : X → Y) (x y : X) : g ∘ Duo x y = Duo (g x) (g y) := by
  funext i; fin_cases i <;> rfl

def LocalBits (f : A → ChainTest P 2) (S : ChainSum)
    (M : P → Finset (BlockPoint S)) (x : S.base) (u v : ChainSlot S x) (i : A) :=
  RealSat (SlotData S x) (f i) (SlotMarks S M x) (Duo u v)

def BaseMarks (f : A → ChainTest P 2) (S : ChainSum)
    (M : P → Finset (BlockPoint S)) (i : A) :=
  (Set.toFinite {x | LocalBits f S M x 0 0 i}).toFinset

def RowFlag (f : A → ChainTest P 2) (S : ChainSum)
    (M : P → Finset (BlockPoint S)) (y : BlockPoint S) :=
  LocalBits f S M y.1 y.2.succ 0

def ColFlag (f : A → ChainTest P 2) (S : ChainSum)
    (M : P → Finset (BlockPoint S)) (y : BlockPoint S) :=
  LocalBits f S M y.1 0 y.2.succ

abbrev BlockVars := Fin 1 ⊕ Fin 1
def CrossPaint (s t : A → Prop) (i : A) : RealFO OrderedLang A (Unit ⊕ BlockVars) :=
  IfTest (.eq (.inl ()) (.inr (.inl 0))) (BitTest (s i))
    (IfTest (.eq (.inl ()) (.inr (.inr 0))) (BitTest (t i)) (.mark i (.inl ())))

def CrossTest (g : RealFO OrderedLang A Empty) (st : (A → Prop) × (A → Prop)) :=
  FreshPaint g (CrossPaint st.1 st.2)

def TestPair {L : ℕ → Type} (D : StructureOn L X) (p : BlockFO L P 1 1)
    (M : P → Finset X) (x y : X) :=
  RealSat D p M (Sum.elim (fun _ => x) (fun _ => y))

variable (f : A → ChainTest P 2) (g : RealFO OrderedLang A Empty)
  (S : ChainSum) (M : P → Finset (BlockPoint S))

def GlobalBit (u v : BlockPoint S) :=
  RealSat (OrderedData S.edge S.order) g (SlotColors S M f (Duo u v)) Empty.elim

theorem cross_blocks (u v : BlockPoint S) (ne : u.1 ≠ v.1) :
    TestPair (OrderedData S.edge S.order) (CrossTest g (RowFlag f S M u,ColFlag f S M v))
      (BaseMarks f S M) u.1 v.1 ↔ GlobalBit f g S M u v := by
  apply fresh_paint
  intro i x
  rw [CrossPaint,if_test,if_test,bit_test,bit_test,slot_color,SlotTruth,map_duo]
  change (if x = u.1 then RowFlag f S M u i else if x = v.1 then ColFlag f S M v i
    else x ∈ BaseMarks f S M i) ↔ LocalBits f S M x (LocalSlot S x u) (LocalSlot S x v) i
  have off (y : BlockPoint S) (h : x ≠ y.1) : LocalSlot S x y = 0 :=
    not_not.mp (mt (active_slot _ _ _).mp (Ne.symm h))
  by_cases a : x = u.1
  · rw [ite_eq_left a,off v (a ▸ ne)]
    subst x; rw [own_slot]; exact Iff.rfl
  rw [ite_eq_right a,off u a]
  by_cases b : x = v.1
  · rw [ite_eq_left b]; subst x; rw [own_slot]; exact Iff.rfl
  rw [ite_eq_right b,off v b]
  exact Set.Finite.mem_toFinset _

def OneBlockResult (x : S.base) (b : A → Prop) :=
  RealSat (OrderedData S.edge S.order) g (fun i =>
    (Set.toFinite {y | if y = x then b i else LocalBits f S M y 0 0 i}).toFinset) Empty.elim

def WithinTest [Finite A] (c : (A → Prop) → Prop) : BlockFO GraphLang (BlockPalette P) 1 1 :=
  .neg (.allOf (fun b : Subtype c => .neg (.allOf (fun i =>
    if b.val i then .subst id SelectDuo (f i) else .neg (.subst id SelectDuo (f i))))))

theorem read_within [Finite A] (c : (A → Prop) → Prop) (x : S.base) (z w : ChainSlot S x) :
    TestPair (SlotData S x) (WithinTest f c) (SlotMarks S M x) z w ↔
    c (LocalBits f S M x z w) := by
  have e : Sum.elim (fun _ : Fin 1 => z) (fun _ : Fin 1 => w) ∘ SelectDuo = Duo z w := by
    funext i; fin_cases i <;> rfl
  simp only [TestPair,WithinTest,RealSat]
  rw [not_forall]
  have t (b : Subtype c) (i : A) :
      RealSat (SlotData S x)
        (if b.val i then .subst id SelectDuo (f i) else .neg (.subst id SelectDuo (f i)))
        (SlotMarks S M x) (Sum.elim (fun _ => z) (fun _ => w)) ↔
      LocalBits f S M x z w i = b.val i := by
    by_cases h : b.val i <;> simp [h,RealSat,e,LocalBits]
  simp only [not_not,t,← funext_iff]
  exact ⟨fun ⟨b,h⟩ => h.symm ▸ b.property,fun h => ⟨⟨_,h⟩,rfl⟩⟩

theorem single_block [Finite A] (u v : BlockPoint S) (x : S.base) (a : u.1 = x) (b : v.1 = x) :
    TestPair (SlotData S x) (WithinTest f (OneBlockResult f g S M x)) (SlotMarks S M x)
      (LocalSlot S x u) (LocalSlot S x v) ↔ GlobalBit f g S M u v := by
  rw [read_within]
  unfold OneBlockResult GlobalBit
  apply iff_of_eq
  congr 1
  funext i
  ext y
  rw [Set.Finite.mem_toFinset,Set.mem_ofPred_eq,slot_color,SlotTruth,map_duo]
  by_cases e : y = x
  · subst y; rw [ite_eq_left rfl]; exact Iff.rfl
  have r : LocalSlot S y u = 0 := not_not.mp (mt (active_slot _ _ _).mp (by grind))
  have l : LocalSlot S y v = 0 := not_not.mp (mt (active_slot _ _ _).mp (by grind))
  rw [ite_eq_right e,r,l]; exact Iff.rfl

end
end SparseFO
