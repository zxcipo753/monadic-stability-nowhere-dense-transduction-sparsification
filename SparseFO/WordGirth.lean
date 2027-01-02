module
public import SparseFO.WordFlips

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO

variable {d n : ℕ} {z x y : WordVertex d} {i j : Fin d}

inductive WordRoute (z : WordVertex d) (i : Fin d) : List (Fin d) → WordVertex d → Prop where
  | start : WordRoute z i [i] (Advance i z)
  | step {l x j} : WordRoute z i l x → l.head? ≠ some j →
      WordRoute z i (j::l) (Advance j x)

theorem route_nonempty {l} (h : WordRoute z i l x) : l ≠ [] := by
  cases h <;> simp

theorem route_extend {l} (h : WordRoute z i l x) (avoid : Advance j x ≠ z) :
    ∃ t, t.length ≤ l.length + 1 ∧ WordRoute z i t (Advance j x) := by
  by_cases e : l.head? = some j
  · cases h with
    | start =>
      have eq : i = j := Option.some.inj e
      subst j
      exact (avoid (advance_back i z)).elim
    | @step l x k h _ =>
      have eq : k = j := Option.some.inj e
      subst j
      rw [advance_back]
      exact ⟨_,by simp only [List.length_cons]; omega,h⟩
  exact ⟨j::l,le_rfl,.step h e⟩

theorem route_away (h : Within WordEdge (· ≠ z) (Advance i z) n y) :
    ∃ t, t.length ≤ n+1 ∧ WordRoute z i t y := by
  induction n generalizing y with
  | zero =>
    rw [← h.2]
    exact ⟨[i],le_rfl,.start⟩
  | succ n ih =>
    rcases h with h|⟨a,x,w,j,rfl⟩
    · obtain ⟨t,b,g⟩ := ih h
      exact ⟨_,Nat.le_succ_of_le b,g⟩
    obtain ⟨t,b,g⟩ := ih w
    obtain ⟨s,c,r⟩ := route_extend g a
    exact ⟨s,by omega,r⟩

def ReadWord (z x : WordVertex d) : List (Fin d) :=
  (x.1 (z.1.symm ⟨[],by simp⟩)).val

theorem read_letter (z : WordVertex d) (j : Fin d) :
    ReadWord z (Advance j z) = [j] := by
  simp [ReadWord,Advance,WordLetter,ToggleWord]

theorem read_route {l} (r : WordRoute z i l x) (size : l.length ≤ d+6) : ReadWord z x = l := by
  induction r with
  | start => exact read_letter _ _
  | @step l x j h diff ih =>
    change ToggleWord j (ReadWord z x) = j::l
    have lt : l.length < d+6 := size
    rw [ih lt.le,toggle_push _ _ diff lt]

theorem word_first {l} (h : WordRoute z i l x) (e : l = [j]) : i = j := by
  cases h with
  | start => exact (List.cons.inj e).1
  | step h _ => exact (route_nonempty h (List.cons.inj e).2).elim

theorem word_girth (d : ℕ) : NoReturn (@WordEdge d) (d+4) := by
  rintro z _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ w
  obtain ⟨l,b,t⟩ := route_away w
  have e : l = [j] := (read_route t (by omega)).symm.trans (read_letter _ _)
  rw [word_first t e]

theorem word_blowups_stable : MonadicallyStable (TwinGraphs (B := WordVertex) (fun _ => WordEdge)) :=
  twin_blowups_stable _ (fun d _ => word_simple d)
    (fun d _ z x y a b w => word_girth d z x y a b (within_longer w (by omega)))

end SparseFO
