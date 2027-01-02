module
public import SparseFO.WriteScheme

@[expose] public section
open Function Filter Finset
open Encodable
namespace SparseFO
section

variable (L : ℕ → Type) [Encodable (Σ n, L n)]

abbrev QueryData := Σ n, ℕ × (Fin n → ℕ)

def PrintedQuery (z : QueryData) : LadderQuery L :=
  ⟨Fin z.1,TestNumber L (Fin z.1) _ z.2.1,z.2.2⟩

def PrintedQuestions (i : ℕ) : LadderQuery L :=
  PrintedQuery L (FromNumber QueryData i ⟨0,0,Fin.elim0⟩)

theorem printed_query (z : QueryData) :
    PrintedQuestions L (encode z) = PrintedQuery L z := by rw [PrintedQuestions,from_number]

variable {L}

def PrintedTheory (h : LadderBook L) : Structures L :=
  fun X D => Nonempty X ∧ ∀ i, Interp D (ForbidLadder (PrintedQuestions L i)
    (Replies h (PrintedQuestions L) i + 1)) Empty.elim

theorem printed_contains {h : LadderBook L} {X : Type} {D : StructureOn L X} (m : Gamma h X D) :
    PrintedTheory h X D := ⟨m.1,fun _ => gamma_forbids m _⟩

theorem printed_bound {h : LadderBook L} {X : Type} {D : StructureOn L X}
    (mem : PrintedTheory h X D) (n j : ℕ) (m : Fin n → Finset X) :
    ¬ Ladder (Evaluate D (TestNumber L (Fin n) (Fin 1 ⊕ Fin 1) j) m)
      (h (Fin n) (TestNumber L _ _ j) + 1) := by
  classical
  rintro ⟨a,b,g⟩
  let z : QueryData := ⟨n,j,fun i => EnumSize ↥(m i)⟩
  let q := PrintedQuery L z
  have t := mem.2 (encode z)
  unfold Replies at t
  rw [printed_query] at t
  let v : QuerySlots q (AnswerBound h q + 1) → X := Sum.elim
    (fun z => ((IndexEnum ↥(m z.1)).symm z.2).val)
    (Sum.elim (fun i => a i 0) (fun j => b j 0))
  have sub : ListedBy (MarkList q (AnswerBound h q + 1)) v m := by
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

theorem printed_stability (h : LadderBook L) : SingletonBounds (PrintedTheory h) := by
  intro P _ f
  let e := IndexEnum P
  obtain ⟨z,t⟩ := test_covers f e id
  let p := TestNumber L (Fin (EnumSize P)) (Fin 1 ⊕ Fin 1) (encode z)
  refine ⟨h _ p + 1,?_⟩
  rintro X D mem m ⟨x,y,g⟩
  apply printed_bound mem (EnumSize P) (encode z) (m ∘ e.symm)
  refine ⟨x,y,fun i j => ?_⟩
  apply Iff.trans _ (g i j)
  unfold Evaluate TestNumber
  rw [from_number,t]
  have eq : (m ∘ e.symm) ∘ e = m := by funext i; simp
  rw [eq,comp_id]

end
end SparseFO
