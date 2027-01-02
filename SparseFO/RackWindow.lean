module
public import SparseFO.RackEndToEnd
public import SparseFO.OracleCertificate

@[expose] public section
open Function Finset
namespace SparseFO

open Encodable
variable {L : ℕ → Type} [ShelfKeys L]

def querySlot (n j : ℕ) := encode (⟨n,j,fun _ => 0⟩ : QueryData)

theorem slot_reply (h : LadderBook L) (n j : ℕ) :
    QueryReplies h (querySlot n j) =
      h (Fin n) (TestNumber L (Fin n) (Fin 1 ⊕ Fin 1) j) := by
  rw [QueryReplies,querySlot,printed_query]
  rfl

/-- The numbers specify tests, not sizes of their mark sets. All choices of
marks on the given input are covered by the same finite list of replies. -/
def UnderReplies (b : ℕ → ℕ) (s : ℕ) : Structures L :=
  fun _ D => ∀ n j, querySlot n j < s → ∀ m,
    ¬ Ladder (Evaluate D (TestNumber L (Fin n) (Fin 1 ⊕ Fin 1) j) m) (b (querySlot n j)+1)

theorem under_replies {X : Type} {D : StructureOn L X} {s : ℕ} {h : LadderBook L}
    (g : Nonempty X → Gamma h X D) : UnderReplies (QueryReplies h) s X D := by
  intro n j _ m
  rw [slot_reply]
  intro t
  obtain ⟨a,d,v⟩ := t
  exact (g ⟨a 0 0⟩).2 (Fin n) (TestNumber L _ _ j) m ⟨a,d,v⟩

theorem earlier_replies {X : Type} {D : StructureOn L X} {b c : ℕ → ℕ} {s t : ℕ}
    (eq : ∀ i < s, b i = c i) (le : s ≤ t) (g : UnderReplies b t X D) :
    UnderReplies c s X D := by
  intro n j lt m
  rw [← eq _ lt]
  exact g n j (lt.trans_le le) m

abbrev Specimen (L : ℕ → Type) := Σ m, InputFamily L m

def SequenceClass (u : ℕ → Specimen L) : Structures L :=
  fun X D => ∃ i, (⟨X,D⟩ : Σ Y, StructureOn L Y) =
    ⟨Fin (u i).1,inputFamily (u i).2⟩

theorem sequence_bound (b : ℕ → ℕ) (u : ℕ → Specimen L)
    (good : ∀ i, UnderReplies b i _ (inputFamily (u i).2)) :
    StableInput (SequenceClass u) := by
  refine ⟨?_,bounds_to_half ?_⟩
  · rintro X F ⟨i,h⟩
    cases h
    infer_instance
  intro P _ f
  let e := IndexEnum P
  obtain ⟨z,t⟩ := test_covers f e id
  let j := encode z
  let q := querySlot (EnumSize P) j
  let B := (range (q+1)).sup fun i => (u i).1
  let N := max (B+1) (b q+1)
  refine ⟨N,?_⟩
  rintro X F ⟨i,h⟩ m bad
  cases h
  by_cases le : i ≤ q
  · have small : AtMostOrder L B _ (inputFamily (u i).2) := by
      refine ⟨inferInstance,?_⟩
      rw [Nat.card_fin]
      exact le_sup (f := fun i => (u i).1) (mem_range.mpr (Nat.lt_succ_of_le le))
    obtain ⟨a,d,v⟩ := bad
    have one : Injective (fun i => a i 0) :=
      fun i j E => ladder_injective v (funext fun r => by rw [Subsingleton.elim r 0]; exact E)
    have y := (Nat.card_le_card_of_injective _ one).trans small.2
    rw [Nat.card_fin] at y
    exact Nat.not_succ_le_self B ((le_max_left _ _).trans y)
  apply good i (EnumSize P) j (lt_of_not_ge le) (m ∘ e.symm)
  obtain ⟨a,d,v⟩ := truncate_ladder (show b q+1 ≤ N from le_max_right _ _) bad
  refine ⟨a,d,fun r k => ?_⟩
  apply Iff.trans _ (v r k)
  unfold Evaluate TestNumber j
  rw [from_number,t]
  have eq : (m ∘ e.symm) ∘ e = m := by funext i; simp
  rw [eq,comp_id]

end SparseFO
