module
public import SparseFO.PacketCompiler

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {m d w : ℕ}

def fieldDirectory (m d : ℕ) : List (FieldBit m d) :=
  .inl () :: (List.finRange (m^d)).flatMap fun i =>
    .inr (i,none) :: (List.finRange (d*(m.log2+1))).map fun j =>
      .inr (i,some (finProdFinEquiv.symm j))

theorem field_member (b : FieldBit m d) : b ∈ fieldDirectory m d := by
  rcases b with ⟨⟩|⟨i,_|p⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨i,List.mem_finRange _,List.mem_cons_self⟩)
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨i,List.mem_finRange _,List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨finProdFinEquiv p,List.mem_finRange _,by simp⟩)⟩)

theorem field_directory_size (m d : ℕ) :
    (fieldDirectory m d).length = 1 + m^d*(d*(m.log2+1)+1) := by
  simp only [fieldDirectory,List.length_cons,List.length_flatMap,List.length_map,
    List.length_finRange,List.map_const',List.sum_replicate,smul_eq_mul]
  omega

abbrev FieldAddress := Option (ℕ × Option (ℕ × ℕ))

def asAddress : FieldBit m d → FieldAddress
  | .inl _ => none
  | .inr (i,u) => some (i.val,u.map fun p => (p.1.val,p.2.val))

theorem address_unique : Injective (asAddress (m := m) (d := d)) := by
  rintro (⟨⟩|⟨i,_|⟨a,b⟩⟩) (⟨⟩|⟨j,_|⟨x,y⟩⟩) <;>
    simp [asAddress,Fin.ext_iff]

variable [Encodable (Σ n, L n)]

def serialKey (b : InputBit L m) := (Encodable.encode b.1,asAddress b.2)

theorem serial_unique : Injective (serialKey (L := L) (m := m)) := by
  rintro ⟨s,b⟩ ⟨t,c⟩ h
  obtain ⟨e,f⟩ := Prod.mk.inj h
  obtain rfl := Encodable.encode_injective e
  exact congrArg (Sigma.mk s) (address_unique f)

variable [Fintype (SymbolSet L)]

def serialDirectory (L : ℕ → Type) [Encodable (Σ n, L n)] [Fintype (SymbolSet L)] (m : ℕ) :
    List (InputBit L m) :=
  (letters L).flatMap fun s => (fieldDirectory m s.1).map (Sigma.mk s)

theorem serial_member (b : InputBit L m) : b ∈ serialDirectory L m :=
  List.mem_flatMap.mpr ⟨b.1,(letters_once L).2 _,List.mem_map.mpr ⟨b.2,field_member _,rfl⟩⟩

theorem serial_length (a : Fits L w) (m : ℕ) :
    (serialDirectory L m).length ≤ (inputWidth L w).atSize m := by
  rw [serialDirectory,List.length_flatMap]
  refine (list_ceiling _ _ _ (fun s => ?_)).trans (loops_times ?_ (le_refl _))
  · rw [List.length_map,field_directory_size]
    exact loops_plus (loops_fixed _ _) (loops_times (packet_capacity a s m).1
      (loops_plus (packet_capacity a s m).2 (loops_fixed _ _)))
  rw [letters,List.length_ofFn]
  exact loops_fixed _ _

def serialPos (s : SymbolSet L) (b : FieldBit m s.1) :=
  ((serialDirectory L m).map serialKey).idxOf (serialKey ⟨s,b⟩)

theorem serial_pos (s : SymbolSet L) (b : FieldBit m s.1) :
    (serialDirectory L m)[serialPos s b]? = some ⟨s,b⟩ ∧
    serialPos s b < (serialDirectory L m).length := by
  have u := List.mem_map_of_mem (f := serialKey) (serial_member (L := L) (m := m) ⟨s,b⟩)
  have t := List.getElem?_idxOf u
  have v := List.idxOf_lt_length_iff.mpr u
  rw [List.length_map] at v
  rw [List.getElem?_map,List.getElem?_eq_getElem v,Option.map_some,Option.some.injEq] at t
  exact ⟨(List.getElem?_eq_getElem v).trans (congrArg some (serial_unique t)),v⟩

end SparseFO
