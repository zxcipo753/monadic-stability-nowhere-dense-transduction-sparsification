module
public import SparseFO.NumberCoverage

@[expose] public section
open Function Filter Finset
open Encodable
namespace SparseFO
section

variable (L : ℕ → Type) [Encodable (Σ n, L n)] {t w : ℕ}

def ReadBook (w : ℕ) (i : Fin t) (d r : Fin t → ℕ) : SortBook L (Fin t) (Fin (w+1)) :=
  ⟨i,0,fun j => TestNumber _ _ _ (d j),fun j => TestNumber _ _ _ (r j)⟩

def PrintedBook (P : SortBook L (Fin t) (Fin (w+1))) :=
  ∃ i d r, P = ReadBook L w i d r

def TableNumber (t w : ℕ) (V : Type) [Fintype V] [DecidableEq V] [Encodable V] (n : ℕ) :
    RawTable L (Fin t) (Fin (w+1)) V :=
  fun z => TestNumber _ _ _ (FromNumber ((V → Fin t) → ℕ) n (fun _ => 0) z)

def PrintedTable {V : Type} [Fintype V] [DecidableEq V] [Encodable V]
    (p : RawTable L (Fin t) (Fin (w+1)) V) :=
  ∃ n, p = TableNumber L t w V n

abbrev EntryData (t : ℕ) := Unit ⊕ (Fin t × Fin t × ℕ × ℕ) ⊕ (Fin t × ℕ × ℕ × ℕ)

variable {L} (P : SortBook L (Fin t) (Fin (w+1))) (level : Fin t → ℕ) (i : Fin t)

def ParseEntry : EntryData t → Option (SortEntry P level i)
  | .inl _ => if h : i = P.real then some (.origin h) else none
  | .inr (.inl (l,r,m,a)) =>
    if h : level l < level i ∧ level r < level i ∧ 0 < m then
      some (.pair l r m (TableNumber _ _ _ _ a) h.1 h.2.1 h.2.2) else none
  | .inr (.inr (l,k,m,a)) =>
    if h : level l < level i ∧ 0 < m ∧ 2*m ≤ k+1 then
      some (.many l k m (TableNumber _ _ _ _ a) h.1 h.2.1 h.2.2) else none

def PrintedEntry {P : SortBook L (Fin t) (Fin (w+1))} {level : Fin t → ℕ} {i : Fin t}
    (e : SortEntry P level i) := ∃ z, ParseEntry P level i z = some e

theorem origin_entry (h : i = P.real) :
    PrintedEntry (SortEntry.origin (P := P) (level := level) h) :=
  ⟨.inl (),by simp [ParseEntry,h]⟩

theorem many_entry (l : Fin t) (k m : ℕ)
    (f : RawTable L (Fin t) (Fin (w+1)) (Fin k ⊕ Unit))
    (a : level l < level i) (b : 0 < m) (d : 2*m ≤ k+1) (g : PrintedTable L f) :
    PrintedEntry (SortEntry.many (P := P) (i := i) l k m f a b d) := by
  obtain ⟨z,rfl⟩ := g
  exact ⟨.inr (.inr (l,k,m,z)),by rw [ParseEntry,dite_eq_left ⟨a,b,d⟩]⟩

theorem pair_entry (l r : Fin t) (m : ℕ)
    (f : RawTable L (Fin t) (Fin (w+1)) (TwoRoles ⊕ Unit))
    (a : level l < level i) (b : level r < level i) (d : 0 < m) (g : PrintedTable L f) :
    PrintedEntry (SortEntry.pair (P := P) (i := i) l r m f a b d) := by
  obtain ⟨z,rfl⟩ := g
  exact ⟨.inr (.inl (l,r,m,z)),by rw [ParseEntry,dite_eq_left ⟨a,b,d⟩]⟩

end
end SparseFO
