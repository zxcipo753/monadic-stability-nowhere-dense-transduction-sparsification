module
public import SparseFO.SerialFields

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w)

def serialKeyGate (r : ℕ) (u : List (Fin m)) (k : TapeKey L m) : Circuit ℕ :=
  if c k.1 = r ∧ List.ofFn k.2 = u then fieldGate (wiredPos k.1) k.2
    else bitLiteral false

def serialRelationGate (r : ℕ) (u : List (Fin m)) := anyBits (serialKeyGate c r u) (inputKeys L m)

variable (x : Fin m) (D : InputFamily L m)

theorem serial_key_gate (r : ℕ) (u : List (Fin m)) (k : TapeKey L m) :
    RunBits (serialInput D) (serialKeyGate c r u k) = true ↔
      c k.1 = r ∧ List.ofFn k.2 = u ∧ relationTruth (D k.1) k.2 := by
  rw [serialKeyGate]
  split
  next h =>
    rw [field_gate _ _ _ _ (wired_read D k.1)]
    simp [h.1,h.2]
  next h => simp only [(bit_literal _ _).1,Bool.false_eq_true]; tauto

theorem serial_relation_gate (r : ℕ) (u : List (Fin m)) :
    RunBits (serialInput D) (serialRelationGate c r u) =
    (tapeTable (loadInput c x (sendInput D)) x).table r u := by
  apply Bool.eq_iff_iff.mpr
  rw [serialRelationGate,any_bits,load_input]
  change _ ↔ (tapeRead r u _).1 = true
  rw [(tape_read _ _ _).1]
  simp only [input_keys,true_and,serial_key_gate,recordsTape,List.mem_map]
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

theorem serial_relation_plan (a : Fits L w) (r : ℕ) (u : List (Fin m)) :
    (bitCode (serialRelationGate c r u)).length ≤ (relationPlan L w).atSize m := by
  have t (k : TapeKey L m) : (bitCode (serialKeyGate c r u k)).length ≤
      ((fieldPlan L w).plus (.fixed 2)).atSize m := by
    rw [serialKeyGate]
    split
    · exact (Nat.le_add_right _ _).trans (loops_plus (serial_field_plan a _ _) (loops_fixed _ _))
    exact (bit_literal (fun _ => false) false).2.trans ((Nat.le_add_left _ _).trans
      (loops_plus (Nat.zero_le _) (loops_fixed _ _)))
  exact (any_length _ _ t).trans (loops_plus (loops_times (keys_bound a m)
    (loops_plus le_rfl (loops_fixed _ _))) (loops_fixed _ _))

end SparseFO
