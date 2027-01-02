module
public import SparseFO.BitFields
public import SparseFO.ZLoadCost

@[expose] public section
open Function Finset Encodable
namespace SparseFO
variable {m d w : ℕ} {L : ℕ → Type} [Fintype (SymbolSet L)]

def inputWidth (L : ℕ → Type) [Fintype (SymbolSet L)] (w : ℕ) :=
  let field := (LoopBound.fixed (w+1)).times linearSlot
  let body := (LoopBound.mk 1 (w+1)).times (field.plus (.fixed 1))
  (LoopBound.fixed (Fintype.card (SymbolSet L))).times ((LoopBound.fixed 1).plus body)

omit [Fintype (SymbolSet L)] in
theorem letter_width (a : Fits L w) (s : SymbolSet L) : s.1 ≤ w+1 := by
  rcases s with ⟨_|k,r⟩
  · exact Nat.zero_le _
  exact Nat.succ_le_succ (a k r)

theorem bit_width (a : Fits L w) (m : ℕ) :
    Fintype.card (InputBit L m) ≤ (inputWidth L w).atSize m := by
  unfold InputBit
  rw [Fintype.card_sigma]
  apply loop_sum _ (loops_fixed _ _)
  intro s
  simp only [FieldBit,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,
    Fintype.card_unit,Fintype.card_fin]
  have pow : m^s.1 ≤ (LoopBound.mk 1 (w+1)).atSize m := by
    simp only [LoopBound.atSize,one_mul]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (letter_width a s))
  exact loops_plus (loops_fixed _ _) (loops_times pow (loops_plus
    (loops_times ((letter_width a s).trans (loops_fixed _ _))
      ((Nat.succ_le_succ (Nat.log2_le_self _)).trans (linear_slot m))) (loops_fixed _ _)))

def scanAllPlan (p b : LoopBound) := (p.times (b.plus (.fixed 6))).plus (.fixed 3)

theorem scan_all_plan {α : Type} (l : List α) (f : α → Circuit ℕ) {p b : LoopBound}
    (le : l.length ≤ p.atSize m) (bound : ∀ i, (bitCode (f i)).length ≤ b.atSize m) :
    (bitCode (allBits f l)).length ≤ (scanAllPlan p b).atSize m := by
  have h : ∀ i, (bitCode (Circuit.neg (f i))).length ≤ b.atSize m + 1 := by
    intro i; simp only [bitCode,List.length_append,List.length_singleton]
    exact Nat.succ_le_succ (bound i)
  have t := any_length _ l h
  simp only [allBits,bitCode,List.length_append,List.length_singleton]
  have e : b.atSize m+1+5 = b.atSize m+6 := by omega
  rw [e] at t
  exact le_trans (by omega : _ ≤ l.length*(b.atSize m+6)+3)
    (loops_plus (loops_times le (loops_plus (le_refl (b.atSize m)) (loops_fixed 6 m)))
      (loops_fixed 3 m))

def walkPlan (p : LoopBound) := ((LoopBound.fixed 2).times p).plus (.fixed 2)

theorem walk_plan {a : ℕ} {p : LoopBound} (h : a ≤ p.atSize m) :
    (bitCode (.atom a)).length + 1 ≤ (walkPlan p).atSize m := by
  simp only [bitCode,walkCode,List.length_append,List.length_singleton,List.length_replicate]
  exact le_trans (by omega : a+1+a+1 ≤ 2*a+2) (loops_plus (loops_times (loops_fixed _ _) h)
    (loops_fixed _ _))

def fieldPlan (L : ℕ → Type) [Fintype (SymbolSet L)] (w : ℕ) :=
  let p := walkPlan (inputWidth L w)
  let digits := scanAllPlan (.fixed (w+1)) (scanAllPlan linearSlot p)
  let row := (p.plus digits).plus (.fixed 1)
  let slots := scanAllPlan ⟨1,w+1⟩ row
  (((LoopBound.fixed 3).times p).plus slots).plus (.fixed 8)

variable [Encodable (Σ n, L n)]

theorem field_plan (a : Fits L w) (s : SymbolSet L) (v : Fin s.1 → Fin m) :
    (bitCode (fieldGate (bitAddress s) v)).length ≤ (fieldPlan L w).atSize m := by
  let p := walkPlan (inputWidth L w)
  let z := bitAddress (m := m) s
  let digits := scanAllPlan (.fixed (w+1)) (scanAllPlan linearSlot p)
  let row := (p.plus digits).plus (.fixed 1)
  have read (j) : (bitCode (.atom (z j))).length + 1 ≤ p.atSize m :=
    walk_plan ((Fin.isLt _).le.trans (bit_width a m))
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
