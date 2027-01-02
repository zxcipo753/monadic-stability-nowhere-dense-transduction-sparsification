module
public import SparseFO.ReadNumbers

@[expose] public section
open Function Filter Finset
open Encodable
namespace SparseFO
section

variable (L : ℕ → Type) [Encodable (Σ n, L n)]

abbrev WrittenData (L : ℕ → Type) (t u b : ℕ) :=
  Fin t × (Fin t → ℕ) × (Fin t → ℕ) × (Fin t → ℕ) × (Fin t → EntryData t) ×
  (Fin u → ℕ) × (Option (Fin b) → ℕ) × ℕ × (PositiveSymbols L → FormulaCode)

def GatherSteps {t w : ℕ} (P : SortBook L (Fin t) (Fin (w+1))) (l : Fin t → ℕ)
    (z : Fin t → EntryData t) : Option (∀ i, SortEntry P l i) :=
  if h : ∀ i, (ParseEntry P l i (z i)).isSome then
    some (fun i => (ParseEntry P l i (z i)).get (h i)) else none

theorem gather_steps {t w : ℕ} (P : SortBook L (Fin t) (Fin (w+1))) (l : Fin t → ℕ)
    (e : ∀ i, SortEntry P l i) (pr : ∀ i, PrintedEntry (e i)) :
    ∃ z, GatherSteps L P l z = some e := by
  unfold PrintedEntry at pr
  choose z h using pr
  refine ⟨z,?_⟩
  have good (i) : (ParseEntry P l i (z i)).isSome := by rw [h]; rfl
  rw [GatherSteps,dite_eq_left good]
  apply congrArg some
  funext i
  exact Option.some.inj ((Option.some_get (good i)).trans (h i))

def WrittenScheme {t w u b : ℕ}
    (F : Description L (Fin t) (Fin (w+1)) (Fin u) (Option (Fin b))) : SchemeData L :=
  {tags := Fin t, slots := Fin (w+1), marks := Fin u, labels := Option (Fin b), desc := F}

def DecodeWritten (w : ℕ) {t u b : ℕ} (z : WrittenData L t u b) : Option (SchemeData L) :=
  let (i,d,r,l,e,g,h,m,p) := z
  let P := ReadBook L w i d r
  (GatherSteps L P l e).map fun step =>
    WrittenScheme L (u := u) (b := b)
      ⟨P,l,step,fun i => TableNumber L t w Unit (g i),
        fun i => TableNumber L t w TwoRoles (h i),fun _ => m+1,fun _ => Nat.succ_pos _,
        fun n a => TextOf _ _ n (p ⟨n,a⟩)⟩

variable [Encodable (PositiveSymbols L)] [Fintype (PositiveSymbols L)]

abbrev SchemeFrame := ℕ × ℕ × ℕ × ℕ × ℕ

def ParseScheme (x : ℕ) : Option (SchemeData L) :=
  match (decode x : Option SchemeFrame) with
  | none => none
  | some (t,w,u,b,z) => match (decode z : Option (WrittenData L t u b)) with
    | none => none
    | some a => DecodeWritten L w a

theorem parse_written (w : ℕ) {t u b : ℕ} (z : WrittenData L t u b) :
    ParseScheme L (encode ((t,w,u,b,encode z) : SchemeFrame)) = DecodeWritten L w z := by
  rw [ParseScheme,encodek]; simp only [encodek]

end
end SparseFO
