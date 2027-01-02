module
public import SparseFO.BitFieldCost

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w)

def keysAt (m : ℕ) (s : SymbolSet L) : List (TapeKey L m) :=
  List.ofFn fun i => ⟨s,(lexSlots m s.1).symm i⟩

def inputKeys (L : ℕ → Type) [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] (m : ℕ) :=
  (letters L).flatMap (keysAt m)

theorem input_keys (k : TapeKey L m) : k ∈ inputKeys L m := by
  obtain ⟨s,v⟩ := k
  exact List.mem_flatMap.mpr ⟨_,(letters_once L).2 s,List.mem_ofFn.mpr
    ⟨lexSlots m s.1 v,by simp⟩⟩

theorem keys_bound (a : Fits L w) (m : ℕ) :
    (inputKeys L m).length ≤ (recordsCount L w).atSize m := by
  have lim (s : SymbolSet L) : (keysAt m s).length ≤ (m+1)^(w+1) := by
    rw [keysAt,List.length_ofFn]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (letter_width a s))
  rw [inputKeys,List.length_flatMap]
  apply (list_ceiling _ _ _ lim).trans
  rw [letters,List.length_ofFn]
  exact le_rfl

def keyGate (r : ℕ) (u : List (Fin m)) (k : TapeKey L m) : Circuit ℕ :=
  if c k.1 = r ∧ List.ofFn k.2 = u then fieldGate (bitAddress k.1) k.2
    else bitLiteral false

def relationGate (r : ℕ) (u : List (Fin m)) := anyBits (keyGate c r u) (inputKeys L m)

variable (x : Fin m) (D : InputFamily L m)

theorem key_gate (r : ℕ) (u : List (Fin m)) (k : TapeKey L m) :
    RunBits (bitInput D) (keyGate c r u k) = true ↔
      c k.1 = r ∧ List.ofFn k.2 = u ∧ relationTruth (D k.1) k.2 := by
  rw [keyGate]
  split
  next h =>
    rw [field_gate _ _ _ _ (bit_address D k.1)]
    simp [h.1,h.2]
  next h => simp only [(bit_literal _ _).1,Bool.false_eq_true]; tauto

theorem relation_gate (r : ℕ) (u : List (Fin m)) :
    RunBits (bitInput D) (relationGate c r u) =
    (tapeTable (loadInput c x (sendInput D)) x).table r u := by
  apply Bool.eq_iff_iff.mpr
  rw [relationGate,any_bits,load_input]
  change _ ↔ (tapeRead r u _).1 = true
  rw [(tape_read _ _ _).1]
  simp only [input_keys,true_and,key_gate,recordsTape,List.mem_map]
  constructor
  · rintro ⟨⟨s,v⟩,e,g,t⟩
    have h : recordsInput (collectInput D) s.1 s.2 v := by rw [collect_input]; exact t
    refine ⟨(⟨s,v⟩,true),h,?_⟩
    exact Prod.ext e (Prod.ext g rfl)
  rintro ⟨⟨⟨s,v⟩,b⟩,h,z⟩
  obtain ⟨e,g,rfl⟩ := Prod.mk.inj z |>.imp_right Prod.mk.inj
  refine ⟨⟨s,v⟩,e,g,?_⟩
  have t : recordsInput (collectInput D) s.1 s.2 v := h
  rw [collect_input] at t
  exact t

def relationPlan (L : ℕ → Type) [Fintype (SymbolSet L)] (w : ℕ) :=
  ((recordsCount L w).times (((fieldPlan L w).plus (.fixed 2)).plus (.fixed 5))).plus (.fixed 2)

theorem relation_plan (a : Fits L w) (r : ℕ) (u : List (Fin m)) :
    (bitCode (relationGate c r u)).length ≤ (relationPlan L w).atSize m := by
  have t (k : TapeKey L m) : (bitCode (keyGate c r u k)).length ≤
      ((fieldPlan L w).plus (.fixed 2)).atSize m := by
    rw [keyGate]
    split
    · exact (Nat.le_add_right _ _).trans (loops_plus (field_plan a _ _) (loops_fixed _ _))
    exact (bit_literal (fun _ => false) false).2.trans ((Nat.le_add_left _ _).trans
      (loops_plus (Nat.zero_le _) (loops_fixed _ _)))
  exact (any_length _ _ t).trans (loops_plus (loops_times (keys_bound a m)
    (loops_plus le_rfl (loops_fixed _ _))) (loops_fixed _ _))

end SparseFO
