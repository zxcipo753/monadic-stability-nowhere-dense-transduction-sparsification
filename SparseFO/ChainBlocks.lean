module
public import SparseFO.Repaint

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

structure ChainSum where
  base : Type
  [finite : Finite base]
  edge : base → base → Prop
  order : base → base → Prop
  len : base → ℕ

attribute [instance] ChainSum.finite

abbrev BlockPoint (S : ChainSum) := Σ x, Fin (S.len x + 1)
abbrev ChainSlot (S : ChainSum) (x : S.base) := Fin (S.len x + 2)
abbrev BlockPalette (P : Type) := Option (Option P)

variable {P A : Type} {n : ℕ} (S : ChainSum)

def BlockGraph (i j : BlockPoint S) := i.2 = 0 ∧ j.2 = 0 ∧ S.edge i.1 j.1

def LocalSlot (x : S.base) (y : BlockPoint S) : ChainSlot S x :=
  if e : y.1 = x then e ▸ y.2.succ else 0

def BlockLine (i j : BlockPoint S) := S.order i.1 j.1 ∨
  (i.1 = j.1 ∧ i.2.val < j.2.val)

def SumData := OrderedData (BlockGraph S) (BlockLine S)
def SumFacts (M : P → Finset (BlockPoint S)) :=
  OrderedFacts (JointGraphTable (BlockGraph S) (BlockLine S)) M

def SlotData (x : S.base) := AdjacencyData (fun i j : ChainSlot S x => i < j)
def SlotMarks (M : P → Finset (BlockPoint S)) (x : S.base) : BlockPalette P → Finset (ChainSlot S x)
  | none => {0}
  | some none => {1}
  | some (some p) => ((M p).image (LocalSlot S x)).erase 0

abbrev ChainTest (P : Type) (n : ℕ) := RealFO GraphLang (BlockPalette P) (Fin n)

def SlotTruth (M : P → Finset (BlockPoint S)) (x : S.base) (p : ChainTest P n)
    (v : Fin n → BlockPoint S) :=
  RealSat (SlotData S x) p (SlotMarks S M x) (LocalSlot S x ∘ v)

def SlotColors (M : P → Finset (BlockPoint S)) (p : A → ChainTest P n)
    (v : Fin n → BlockPoint S) (i : A) : Finset S.base :=
  (Set.toFinite {x | SlotTruth S M x (p i) v}).toFinset

theorem slot_color (M : P → Finset (BlockPoint S)) (p : A → ChainTest P n)
    (v : Fin n → BlockPoint S) (i : A) (x) :
    x ∈ SlotColors S M p v i ↔ SlotTruth S M x (p i) v := Set.Finite.mem_toFinset _

theorem own_slot (y : BlockPoint S) : LocalSlot S y.1 y = y.2.succ := by simp [LocalSlot]

theorem active_slot (x) (y : BlockPoint S) : LocalSlot S x y ≠ 0 ↔ y.1 = x := by
  by_cases e : y.1 = x
  · subst x; simp [own_slot]
  simp [LocalSlot,e]

theorem slot_injective {x} {y z : BlockPoint S} (a : LocalSlot S x y ≠ 0)
    (b : LocalSlot S x y = LocalSlot S x z) : y = z := by
  have g := (active_slot _ _ _).mp a
  have t := (active_slot _ _ _).mp (show LocalSlot S x z ≠ 0 from b ▸ a)
  rcases y with ⟨i,u⟩
  rcases z with ⟨j,v⟩
  change i = x at g
  change j = x at t
  subst i; subst j
  simp [LocalSlot] at b
  exact congrArg (Sigma.mk x) b

theorem marked_slot (x) (y : BlockPoint S) (M : P → Finset (BlockPoint S)) (i : P) :
    LocalSlot S x y ∈ SlotMarks S M x (some (some i)) ↔ y.1 = x ∧ y ∈ M i := by
  rw [SlotMarks,mem_erase,active_slot,mem_image]
  refine and_congr_right fun e => ?_
  exact ⟨fun ⟨z,h,t⟩ => slot_injective S ((active_slot _ _ _).mpr e) t.symm ▸ h,
    fun h => ⟨y,h,rfl⟩⟩

theorem center_slot (x) (y : BlockPoint S) (M : P → Finset (BlockPoint S)) :
    LocalSlot S x y ∈ SlotMarks S M x (some none) ↔ y.1 = x ∧ y.2 = 0 := by
  rw [SlotMarks,mem_singleton]
  by_cases e : y.1 = x
  · subst x; rw [own_slot,and_iff_right rfl]
    exact ⟨fun t => by have := congrArg Fin.val t; simp at this; exact this,
      fun t => by rw [t]; rfl⟩
  simp [LocalSlot,e]

def Factored (p : Sentence P Bool Empty n) :=
  ∃ (A : Type) (_ : Finite A) (f : A → ChainTest P n) (g : RealFO OrderedLang A Empty),
  ∀ (S : ChainSum) M v, RealSat (OrderedData S.edge S.order) g (SlotColors S M f v) Empty.elim ↔
    Sat (SumFacts S M) p v

theorem factor_single (p : Sentence P Bool Empty n) (f : ChainTest P n)
    (t : ∀ (S : ChainSum) M v, (∃ x, SlotTruth S M x f v) ↔ Sat (SumFacts S M) p v) :
    Factored p := by
  refine ⟨Unit,inferInstance,fun _ => f,.ex (I := Unit) (.mark () (.inl ())),fun S M v => ?_⟩
  apply Iff.trans _ (t _ _ _)
  exact ⟨fun ⟨w,h⟩ => ⟨w (),(slot_color _ _ _ _ _ _).mp h⟩,
    fun ⟨x,h⟩ => ⟨Point x,(slot_color _ _ _ _ _ _).mpr h⟩⟩

end
end SparseFO
