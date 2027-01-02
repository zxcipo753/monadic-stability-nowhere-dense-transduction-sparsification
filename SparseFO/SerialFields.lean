module
public import SparseFO.SerialTape

@[expose] public section
open Function Finset
namespace SparseFO
variable {m d w : ℕ} {L : ℕ → Type} [Fintype (SymbolSet L)]

variable [Encodable (Σ n, L n)]

theorem serial_field_plan (a : Fits L w) (s : SymbolSet L) (v : Fin s.1 → Fin m) :
    (bitCode (fieldGate (wiredPos s) v)).length ≤ (fieldPlan L w).atSize m := by
  let p := walkPlan (inputWidth L w)
  let z := wiredPos (m := m) s
  let digits := scanAllPlan (.fixed (w+1)) (scanAllPlan linearSlot p)
  let row := (p.plus digits).plus (.fixed 1)
  have read (j) : (bitCode (.atom (z j))).length + 1 ≤ p.atSize m :=
    walk_plan ((wired_pos s j).2.le.trans (serial_length a m))
  have one (i) : (bitCode (slotGate z v i)).length ≤ row.atSize m := by
    rw [slotGate,bitCode,List.length_append,List.length_append,List.length_singleton]
    refine loops_plus (loops_plus ((Nat.le_succ _).trans (read _)) ?_) (loops_fixed _ _)
    apply scan_all_plan _ _ (by rw [List.length_finRange]; exact (letter_width a s).trans (loops_fixed _ _))
    intro j
    apply scan_all_plan _ _ (by rw [List.length_finRange]; exact
      (Nat.succ_le_succ (Nat.log2_le_self m)).trans (linear_slot _))
    intro k
    unfold matchDigit
    split
    · exact (Nat.le_succ _).trans (read _)
    rw [bitCode,List.length_append,List.length_singleton]
    exact read _
  have pow : (List.finRange (m^s.1)).length ≤ (LoopBound.mk 1 (w+1)).atSize m := by
    simp only [List.length_finRange,LoopBound.atSize,one_mul]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (letter_width a s))
  have t := any_length _ (List.finRange (m^s.1)) one
  apply le_trans _ (loops_plus (loops_plus (loops_times (loops_fixed 3 m) (le_refl (p.atSize m)))
    (loops_plus (loops_times pow (loops_plus (le_refl (row.atSize m)) (loops_fixed 6 m)))
      (loops_fixed 3 m))) (loops_fixed 8 m))
  have f := read (.inl ())
  have g := read (.inr (lexSlots m s.1 v,none))
  change (bitCode (fieldGate z v)).length ≤ _
  have r := Nat.mul_le_mul_left (List.finRange (m^s.1)).length (show row.atSize m+5 ≤ row.atSize m+6 by omega)
  simp only [fieldGate,eitherBit,bitCode,List.length_append,List.length_singleton] at f g ⊢
  omega

end SparseFO
