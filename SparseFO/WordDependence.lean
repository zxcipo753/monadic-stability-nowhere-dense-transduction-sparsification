module
public import SparseFO.BlockQuantifier

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO

def PrefixPart {n : ℕ} (j : ℕ) (i : Fin (n+1)) : Fin (n+1) :=
  if i.val ≤ j then 0 else i

def LineTable (n : ℕ) (_ : Unit) (i j : Fin n) := i < j

theorem prefix_flat {n : ℕ} (j : ℕ) :
    Nonempty (RedMap (LineTable (n+1)) 0 (PrefixPart j)) := by
  have mono (x y : Fin (n+1)) : PrefixPart j x ≤ PrefixPart j y ↔
      x ≤ y ∨ x.val ≤ j := by
    have zero : (0 : Fin (n+1)).val = 0 := rfl
    unfold PrefixPart
    split <;> split <;> omega
  have test {x y : Fin (n+1)} (e : PrefixPart j x ≠ PrefixPart j y) :
      x < y ↔ PrefixPart j x < PrefixPart j y := by
    constructor
    · exact fun a => lt_of_le_of_ne ((mono x y).mpr (.inl a.le)) e
    exact fun a => lt_of_not_ge fun h => a.not_ge ((mono y x).mpr (.inl h))
  have flat (a b : Fin (n+1)) (ne : a ≠ b) : FlatCell (LineTable (n+1)) (PrefixPart j) a b := by
    intro _ x y z w p q t u
    unfold LineTable
    rw [test (x := x) (y := y) (by grind),test (x := z) (y := w) (by grind),p,q,t,u]
  refine ⟨⟨fun a => {a},fun _ => mem_singleton_self _,by simp,?_⟩⟩
  intro a b h
  have ne : b ≠ a := by simpa using h
  exact ⟨flat _ _ ne.symm,flat _ _ ne⟩

theorem finite_line_width (n : ℕ) : TwinWidthLE (LineTable (n+1)) 0 := by
  have zero : (0 : Fin (n+1)).val = 0 := rfl
  have step (m j : ℕ) (e : j+m = n) : Contracts (LineTable (n+1)) 0 (PrefixPart j) := by
    induction m generalizing j with
    | zero =>
      apply Contracts.last
      intro x y
      unfold PrefixPart; split <;> split <;> omega
    | succ m ih =>
      let a : Fin (n+1) := ⟨j+1,by omega⟩
      refine .merge (prefix_flat j).some a 0 (by simp [a,Fin.ext_iff])
        ⟨a,by simp [PrefixPart,a]⟩ ⟨0,by simp [PrefixPart]⟩ ?_
      have eq : Fuse a 0 (PrefixPart j) = PrefixPart (j+1) := by
        funext x
        unfold Fuse PrefixPart a
        have val : (⟨j+1,by omega⟩ : Fin (n+1)).val = j+1 := rfl
        split_ifs <;> omega
      rw [eq]
      exact ih _ (by omega)
  have eq : (PrefixPart 0 : Fin (n+1) → _) = id := by
    funext i; simp only [PrefixPart,id_eq]; split <;> omega
  unfold TwinWidthLE
  rw [← eq]
  exact step n 0 (by omega)

def ChainInputs : Structures GraphLang := fun X D =>
  ∃ n, (⟨X,D⟩ : Σ Y, StructureOn GraphLang Y) =
    ⟨Fin (n+1),AdjacencyData (fun x y => x < y)⟩

theorem chains_dependent : MonadicallyDependent ChainInputs := by
  apply width_dependent (d := 0)
  rintro X D ⟨n,t⟩
  cases t
  exact ⟨_,_,fun _ s => .inr (.inr ⟨s.1,s.2,(),fun _ => Iff.rfl⟩),finite_line_width n⟩

end SparseFO
