module
public import SparseFO.VertexNumbers

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {m n : ℕ}

def writeTuples : List (Fin n → Fin m) → Vector Bool (m^n)
  | [] => Vector.replicate _ false
  | v::l => (writeTuples l).set (lexSlots m n v).val true

theorem write_tuples (u : Fin n → Fin m) (l : List (Fin n → Fin m)) :
    (writeTuples l)[(lexSlots m n u).val] = true ↔ u ∈ l := by
  induction l with
  | nil => simp [writeTuples]
  | cons v l ih =>
    rw [writeTuples,Vector.getElem_set,List.mem_cons]
    split
    next h =>
      have b := (lexSlots m n).injective (Fin.ext h)
      simp [b]
    next h =>
      have t : u ≠ v := fun e => h (by rw [e])
      simp only [t,false_or,ih]

def normalizeTable : RelationData m n → (Fin n → Fin m) → Bool
  | .dense f => fun v => f (lexSlots m n v)
  | .listed l _ =>
    let y := writeTuples l
    fun v => y[(lexSlots m n v).val]

theorem normalize_table (a : RelationData m n) (v : Fin n → Fin m) :
    normalizeTable a v = true ↔ relationTruth a v := by
  cases a with
  | dense => rfl
  | listed l _ => exact write_tuples v l

def beforeNumber (i : Fin m) (j : Fin (i.val+1)) : Fin m :=
  ⟨m-(i.val+1)+j.val,by omega⟩

def sliceBitsFor (R : InputFamily L m) (i : Fin m) : SliceBits L i.val :=
  fun n u =>
    let read := normalizeTable (R ⟨n,u⟩)
    fun v => read (beforeNumber i ∘ (finSuccEquiv i.val).symm ∘ v)

theorem slice_bits_for (R : InputFamily L m) (i : Fin m) (n : ℕ) (u : L n)
    (v : Fin n → Option (Fin i.val)) :
    sliceBitsFor R i n u v = true ↔ extensionData R i n u v := by
  rw [sliceBitsFor,normalize_table,extensionData,pushModel,restrictionInput,dense_copy]
  rfl

theorem tuple_entries (l : List (Fin n → Fin m)) (h : l.Nodup) : l.length ≤ m^n := by
  simpa only [List.toFinset_card_of_nodup h,Fintype.card_fun,Fintype.card_fin] using
    card_le_univ l.toFinset

end SparseFO
