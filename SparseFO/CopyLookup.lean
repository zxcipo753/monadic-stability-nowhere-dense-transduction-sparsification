module
public import SparseFO.ScatterPins
public import SparseFO.GuardQuestion

@[expose] public section
open Function Finset
namespace SparseFO


variable {m n : ℕ} {P U W : Type}

inductive SeekPosition (p : Fin m → Fin n) (i : Fin n) : List (Fin m) → ℕ → Option (Fin m) → Prop where
  | miss : SeekPosition p i [] 1 none
  | found {x xs} (eq : i = p x) : SeekPosition p i (x::xs) 1 (some x)
  | next {x xs d z} (ne : i ≠ p x) (r : SeekPosition p i xs d z) :
      SeekPosition p i (x::xs) (1+d) z

theorem seek_position (p : Fin m → Fin n) (i : Fin n) (l : List (Fin m)) :
    SeekPosition p i l (positionVisits p i l) (l.find? fun x => decide (some i = some (p x))) := by
  induction l with
  | nil => exact .miss
  | cons x xs h =>
    by_cases eq : i = p x
    · have yes : some i = some (p x) := congrArg some eq
      rw [positionVisits,ite_eq_left eq,List.find?_cons,decide_eq_true yes]
      exact .found eq
    have no : some i ≠ some (p x) := fun v => eq (Option.some.inj v)
    rw [positionVisits,ite_eq_right eq,List.find?_cons,decide_eq_false no]
    exact .next eq h

def copyBack (p : Fin m → Fin n) := portVector fun i => findSource p (some i)

theorem copy_back (p : Fin m → Fin n) :
    ∀ i, SeekPosition p i (List.finRange m)
      (positionVisits p i (List.finRange m)) (copyBack p i) := by
  intro i
  rw [copyBack,port_vector]
  exact seek_position p i _

/-- Each output cell reads at most one source cell after the inverse
array has been installed. -/
def copyColors (base : MarkInput n U) (back : Fin n → Option (Fin m))
    (M : P → Fin m → Bool) : MarkInput n (U ⊕ P)
  | .inl j,i => base j i
  | .inr j,i => ((back i).map (M j)).getD false

theorem copy_colors (v : Fin n ≃ W) (G : Facts U Unit Empty W)
    (p : Fin m → W) (h : Injective p) (M : P → Finset (Fin m)) :
    copyColors (indexedMarks v G) (copyBack (v.symm ∘ p)) (fun j i => decide (i ∈ M j)) =
      indexedMarks v (markedHost G p M) := by
  classical
  funext j i
  apply Bool.eq_iff_iff.mpr
  cases j with
  | inl j =>
    simp only [copyColors,indexedMarks,decide_eq_true_eq]
    rfl
  | inr j =>
    rw [indexedMarks,decide_eq_true_eq]
    simp only [copyColors,markedHost,Sum.elim_inr,copyBack,port_vector]
    have eq (x) : findSource (v.symm ∘ p) (some i) = some x ↔ p x = v i := by
      rw [find_source (v.symm.injective.comp h),Option.some.injEq,comp_apply,
        ← Equiv.apply_eq_iff_eq v,Equiv.apply_symm_apply,eq_comm]
    cases w : findSource (v.symm ∘ p) (some i) with
    | none =>
      refine ⟨by simp,?_⟩
      rintro ⟨x,_,r⟩
      exact False.elim (by have := (eq x).mpr r; simp [w] at this)
    | some x =>
      simp only [Option.map_some,Option.getD_some,decide_eq_true_eq]
      have r := (eq x).mp w
      exact ⟨fun a => ⟨x,a,r⟩,fun ⟨z,b,t⟩ => (h (t.trans r.symm)) ▸ b⟩

end SparseFO
