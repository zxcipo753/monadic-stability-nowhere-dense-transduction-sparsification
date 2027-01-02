module
public import SparseFO.ZGraphFile

@[expose] public section
open Function Finset Encodable
namespace SparseFO
variable {L : ℕ → Type} [Fintype (L 0)] [Encodable (L 0)] (G : SchemeData L) [SchemeWiring G]

def dictionary (A : Type) [Fintype A] [Encodable A] : List A := List.ofFn fintypeEquivFin.symm

theorem dictionary_full {A : Type} [Fintype A] [Encodable A] (x : A) : x ∈ dictionary A :=
  List.mem_ofFn.mpr ⟨_,fintypeEquivFin.symm_apply_apply x⟩

def labelList : List (SchemeColors G) :=
  [.base,.marker] ++ (dictionary G.labels).map Tag.left ++ (dictionary G.labels).map Tag.right ++
    (dictionary (G.tags ⊕ G.marks)).map Tag.data ++ (dictionary (L 0)).map Tag.truth

theorem label_list (t : SchemeColors G) : t ∈ labelList G := by
  cases t <;> simp [labelList,dictionary_full]

variable {m : ℕ} (c : SymbolIndex L) (s : InputTape m) (x : Fin m)

abbrev rowsRadix (G : SchemeData L) [SchemeWiring G] (m : ℕ) := radixOrder G.tags G.slots m
abbrev rowTotal (G : SchemeData L) [SchemeWiring G] (m : ℕ) := Fintype.card G.tags*m^Fintype.card G.slots
abbrev rowArray := tapeMatrix s x c G (rowsRadix G m)
abbrev rowTests := matrixRows (rowsRadix G m) (rowArray G c s x)
abbrev storedTable := matrixBits (tapeTable s x) (rowsRadix G m) (rowArray G c s x)
abbrev portHost := GraphHost (ReadBits (storedTable G c s x))

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem radix_kept (v : Fin m) :
    FirstRow (rowTests G c s x) (matrixIndex (rowsRadix G m) v) = true := by
  unfold rowTests rowArray
  rw [tape_matrix]
  exact generated_first _ _ _ _ _

def portPoint (v : Fin m) : Vertex G.labels (KeptRow (rowTests G c s x)) :=
  .base ⟨_,radix_kept G c s x v⟩

def emitFile (i : ℕ) :=
  writeFile (storedTable G c s x) (i+1) (compactRows (rowTests G c s x)) (labelList G)
    (portPoint G c s x)

theorem emit_file (i : ℕ) :
    ExactFile (portHost G c s x) (i+1) (portPoint G c s x) (emitFile G c s x i) :=
  write_file _ _ _ _ _ (directory_rows _).1 (directory_rows _).2.1 (label_list G)

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem radix_correct {r b : ℕ} (ok : Passing G.desc (SuppliedData c (tapeTable s x)))
    (ban : ¬ CliqueMinor ((BuiltHost G.desc (SuppliedData c (tapeTable s x))).binary ()) r b) :
    CorrectGraph (portHost G c s x) (LocalReader G.desc) (SuppliedData c (tapeTable s x))
      (portPoint G c s x) ∧ Simple ((portHost G c s x).binary ()) ∧
      ¬ CliqueMinor ((portHost G c s x).binary ()) r b := by
  have good : validMatrix c (tapeTable s x) (rowsRadix G m) (rowArray G c s x) r b := by
    unfold rowArray
    rw [tape_matrix]
    exact generated_valid _ _ _ _ ok ban
  obtain ⟨_,v⟩ := good
  exact v

/-- Empty universes use the same directory convention and index zero. -/
def markerFile (f : L 0 → Bool) :=
  writeFile (noRows G f) 0 [] (labelList G) (Fin.elim0 (α := Vertex G.labels Empty))

theorem marker_file (f : L 0 → Bool) :
    ExactFile (GraphHost (ReadBits (noRows G f))) 0 Fin.elim0 (markerFile G f) :=
  write_file _ _ _ _ _ List.nodup_nil (fun y : Empty => y.elim) (label_list G)

end SparseFO
