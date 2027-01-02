module
public import SparseFO.BitExtract

@[expose] public section
open Function Finset Encodable
namespace SparseFO
variable {L : ℕ → Type} [Encodable (Σ n, L n)] {m w : ℕ}

def findField (s : SymbolSet L) (a : FieldBit m s.1) : List (SymbolSet L) → Cursor
  | [] => .stop false
  | t::l =>
    if encode t = encode s then packetReader a else passPacket m t.1 (findField s a l)

def packets (D : InputFamily L m) (l : List (SymbolSet L)) := l.flatMap (fun s => packet (D s))

theorem find_field (D : InputFamily L m) (s : SymbolSet L) (a : FieldBit m s.1)
    (l : List (SymbolSet L)) (h : s ∈ l) :
    (cursorRun (findField s a l) (packets D l)).1 = fieldBits (D s) a := by
  induction l with
  | nil => simp at h
  | cons t l ih =>
    rw [findField,packets,List.flatMap_cons]
    split
    next e =>
      obtain rfl := encode_injective e
      exact packet_reader _ _ _
    next e =>
      rw [pass_packet]
      exact ih ((List.mem_cons.mp h).resolve_left (fun b => e (congrArg encode b.symm)))

def rowCapacity (w : ℕ) : LoopBound := ⟨1,w+1⟩
def digitCapacity (w : ℕ) := (LoopBound.fixed (w+1)).times linearSlot
def readerCapacity (w : ℕ) :=
  let u := rowCapacity w
  let v := digitCapacity w
  (((LoopBound.fixed 10).plus u).plus v).plus (u.times (v.plus (.fixed 2)))

def skipCapacity (w : ℕ) (c : LoopBound) :=
  let u := rowCapacity w
  let v := digitCapacity w
  ((c.plus u).plus (((u.plus (.fixed 1)).times (c.plus (.fixed 1))).plus (u.times v))).plus (.fixed 1)

def directoryCapacity (w : ℕ) : ℕ → LoopBound
  | 0 => .fixed 1
  | n+1 => (readerCapacity w).plus (skipCapacity w (directoryCapacity w n))

omit [Encodable (Σ n, L n)] in
theorem packet_capacity (a : Fits L w) (s : SymbolSet L) (m : ℕ) :
    m^s.1 ≤ (rowCapacity w).atSize m ∧
      s.1*(m.log2+1) ≤ (digitCapacity w).atSize m := by
  have b := letter_width a s
  refine ⟨?_,loops_times (b.trans (loops_fixed _ _))
    ((Nat.succ_le_succ (Nat.log2_le_self m)).trans (linear_slot m))⟩
  simp only [rowCapacity,LoopBound.atSize,one_mul]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) b)

theorem directory_capacity (a : Fits L w) (s : SymbolSet L) (i : FieldBit m s.1)
    (l : List (SymbolSet L)) :
    cursorSize (findField s i l) ≤ (directoryCapacity w l.length).atSize m := by
  induction l with
  | nil => exact loops_fixed _ _
  | cons t l ih =>
    rw [findField,List.length_cons,directoryCapacity]
    split
    · obtain ⟨r,d⟩ := packet_capacity a s m
      exact (packet_size i).trans ((Nat.le_add_right _ _).trans (loops_plus
        (loops_plus (loops_plus (loops_plus (loops_fixed _ _) r) d)
          (loops_times r (loops_plus d (loops_fixed _ _)))) (le_refl _)))
    obtain ⟨r,d⟩ := packet_capacity a t m
    rw [passPacket,cursorSize,advance_size,pass_size]
    exact (Nat.le_add_left _ _).trans (loops_plus (le_refl _)
      (loops_plus (loops_plus (loops_plus ih r) (loops_plus
        (loops_times (loops_plus r (loops_fixed _ _)) (loops_plus ih (loops_fixed _ _)))
        (loops_times r d))) (loops_fixed _ _)))

end SparseFO
