module
public import SparseFO.SerialTape

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    {m w : ℕ}

def trackLimit (L : ℕ → Type) [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] (w : ℕ) :=
  (((LoopBound.fixed ((univ.sup fun s : SymbolSet L => Encodable.encode s)+w+10)).plus
    (rowCapacity w)).plus linearSlot)

theorem track_length (a : Fits L w) (b : InputBit L m) :
    (keyTrack (serialKey b)).length ≤ (trackLimit L w).atSize m := by
  rcases b with ⟨s,v⟩
  have h := le_sup (f := fun z : SymbolSet L => Encodable.encode z) (mem_univ s)
  have d := letter_width a s
  apply le_trans _ (loops_plus (loops_plus (loops_fixed _ _) (packet_capacity a s m).1)
    (linear_slot _))
  have t := Nat.log2_le_self m
  rcases v with ⟨⟩|⟨i,_|⟨u,q⟩⟩ <;>
    simp [keyTrack,unaryTrack,serialKey,asAddress,slotTrack] <;> omega

def locateLimit (L : ℕ → Type) [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] (w : ℕ) :=
  (LoopBound.fixed 1).plus ((inputWidth L w).times
    (((LoopBound.fixed 4).times (trackLimit L w)).plus (.fixed 5)))

theorem wire_search (a : Fits L w) (s : SymbolSet L) (b : FieldBit m s.1) :
    (wireSearch s b).2 ≤ (locateLimit L w).atSize m := by
  apply (locate_track (serialKey ⟨s,b⟩) ((serialDirectory L m).map serialKey)).2.trans
  rw [List.map_map]
  apply loops_plus (loops_fixed _ _)
  apply (list_ceiling _ _ _ (fun i => ?_)).trans (loops_times (serial_length a m) le_rfl)
  exact loops_plus (loops_times (loops_fixed _ _) (track_length a i)) (loops_fixed _ _)

end SparseFO
