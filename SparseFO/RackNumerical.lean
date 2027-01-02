module
public import SparseFO.RackGraphQuote

@[expose] public section
open Function Finset
namespace SparseFO

open Encodable
variable {L : ℕ → Type} {X P : Type} {K : Structures L}

def toBoolArgs : Fin 1 ⊕ Fin 1 → Bool := Sum.elim (fun _ => false) (fun _ => true)

def bookPrices (h : LadderBook L) : WiredBounds L :=
  fun P _ _ f _ => h P (.subst id (EndPair (.inl 0) (.inr 0)) f)

theorem book_prices (h : LadderBook L) (sub : ∀ X D, K X D → Nonempty X → Gamma h X D) :
    Controls K (bookPrices h) := by
  rintro P _ _ f w X _ D mem M ⟨a,c,l⟩
  apply (sub _ _ mem ⟨a 0⟩).2 P (.subst id (EndPair (.inl 0) (.inr 0)) f) M
  refine ⟨fun i _ => a i,fun j _ => c j,fun i j => ?_⟩
  have eq : Sum.elim (fun _ : Fin 1 => a i) (fun _ : Fin 1 => c j) ∘ EndPair (.inl 0) (.inr 0) =
      EndPair (a i) (c j) := funext fun b => by cases b <;> rfl
  rw [Evaluate,RealSat,eq,comp_id]
  exact l i j

def piecePrices (h : WiredBounds L) : WiredBounds L :=
  fun P _ _ _ w => h (Option P) _ (restrictWire w)

theorem piece_prices (h : WiredBounds L) (ok : Controls K h)
    (fin : ∀ X D, K X D → Finite X) : Controls (PiecesOf K) (piecePrices h) := by
  rintro P _ _ f w X _ D ⟨Y,E,u,m,p⟩ M ⟨a,c,l⟩
  unfold piecePrices at a c l
  let _ := fin _ _ m
  let _ := Fintype.ofFinite X
  apply ok _ _ (restrictWire w) _ _ m (pieceMarks u M)
  refine ⟨u ∘ a,u ∘ c,fun i j => ?_⟩
  have e : EndPair ((u ∘ a) i) ((u ∘ c) j) = u ∘ EndPair (a i) (c j) :=
    funext fun b => by cases b <;> rfl
  rw [ReadEdge,e,on_piece D E u p]
  exact l i j

variable [ShelfKeys L]

def wiredSlot (h : WiredBounds L) (n j : ℕ) :=
  h (Fin n) (.subst id toBoolArgs (TestNumber L (Fin n) _ j)) (.subst (wireNumber j))

def numericalReply (h : WiredBounds L) (i : ℕ) :=
  let z := FromNumber QueryData i ⟨0,0,Fin.elim0⟩
  wiredSlot h z.1 z.2.1

def NumericalTheory (h : WiredBounds L) : Structures L := fun X D =>
  Nonempty X ∧ ∀ i, Interp D (ForbidLadder (PrintedQuestions L i) (numericalReply h i+1)) Empty.elim

theorem numerical_bound {h : WiredBounds L} {X : Type} {D : StructureOn L X}
    (mem : NumericalTheory h X D) (n j : ℕ) (m : Fin n → Finset X) :
    ¬ Ladder (Evaluate D (TestNumber L (Fin n) (Fin 1 ⊕ Fin 1) j) m)
      (wiredSlot h n j + 1) := by
  classical
  rintro ⟨a,b,g⟩
  let z : QueryData := ⟨n,j,fun i => EnumSize ↥(m i)⟩
  let q := PrintedQuery L z
  have t := mem.2 (encode z)
  rw [printed_query,numericalReply,from_number] at t
  let v : QuerySlots q (wiredSlot h n j + 1) → X := Sum.elim
    (fun z => ((IndexEnum ↥(m z.1)).symm z.2).val)
    (Sum.elim (fun i => a i 0) (fun j => b j 0))
  have sub : ListedBy (MarkList q (wiredSlot h n j + 1)) v m := by
    intro i x
    constructor
    · intro e
      refine ⟨.inl ⟨i,IndexEnum ↥(m i) ⟨x,e⟩⟩,List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩,?_⟩
      exact congrArg Subtype.val ((IndexEnum ↥(m i)).symm_apply_apply ⟨x,e⟩).symm
    rintro ⟨_,u,rfl⟩
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp u
    exact ((IndexEnum ↥(m i)).symm k).property
  apply (forbid_ladder _ _ _).mp t v m sub
  intro i j
  have eq : v ∘ RowSlots q i j = Sum.elim (a i) (b j) := by
    funext k
    rcases k with k|k <;> rw [Subsingleton.elim k 0] <;> rfl
  rw [eq]
  exact g i j

theorem numerical_stability (h : WiredBounds L) : SingletonBounds (NumericalTheory h) := by
  intro P _ f
  let e := IndexEnum P
  obtain ⟨z,t⟩ := test_covers f e id
  refine ⟨wiredSlot h (EnumSize P) (encode z) + 1,?_⟩
  rintro X D mem m ⟨x,y,g⟩
  apply numerical_bound mem (EnumSize P) (encode z) (m ∘ e.symm)
  refine ⟨x,y,fun i j => ?_⟩
  apply Iff.trans _ (g i j)
  unfold Evaluate TestNumber
  rw [from_number,t]
  have eq : (m ∘ e.symm) ∘ e = m := by funext i; simp
  rw [eq,comp_id]

end SparseFO
