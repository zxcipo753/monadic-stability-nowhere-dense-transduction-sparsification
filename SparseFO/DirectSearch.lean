module
public import SparseFO.Fallback
public import SparseFO.IndexReader

@[expose] public section
open Function Finset
namespace SparseFO

structure SchemeData (L : ℕ → Type) where
  tags : Type
  slots : Type
  marks : Type
  labels : Type
  [eqTags : DecidableEq tags]
  [nt : Finite tags]
  [ns : Finite slots]
  [nm : Finite marks]
  [nl : Finite labels]
  desc : Description L tags slots marks labels

attribute [instance] SchemeData.eqTags SchemeData.nt SchemeData.ns SchemeData.nm SchemeData.nl

variable {L : ℕ → Type} {X J : Type} {D : StructureOn L X} {w k : ℕ}
    [Finite (PositiveSymbols L)]

def ProductScheme (a : Fits L w) (n : ℕ) : SchemeData L where
  tags := Slots w
  slots := Slots w
  marks := PositiveSymbols L
  labels := Slots w
  desc := Fallback a n

def PassesAt (S : ℕ → SchemeData L) (D : StructureOn L X) (j : ℕ) :=
  Interp D (LocalOK (S j).desc) Empty.elim

def FirstPass (S : ℕ → SchemeData L) (D : StructureOn L X) (j : ℕ) :=
  PassesAt S D j ∧ ∀ i, PassesAt S D i → j ≤ i

theorem first_pass_unique {S : ℕ → SchemeData L} {i j : ℕ}
    (u : FirstPass S D i) (v : FirstPass S D j) : i = j :=
  le_antisymm (u.2 _ v.1) (v.2 _ u.1)

theorem direct_termination [Finite X] (S : ℕ → SchemeData L) (a : Fits L w)
    (covers : ∀ n, ∃ i, S i = ProductScheme a n) (D : StructureOn L X) :
    ∃ j, FirstPass S D j := by
  classical
  let _ := Fintype.ofFinite X
  have few (f : Fin (Fintype.card X + 1) → X) : ¬ Injective f := by
    intro inj
    have e := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fin] at e
    omega
  obtain ⟨j,e⟩ := covers (Fintype.card X)
  have ok : PassesAt S D j := by
    apply (congrArg (fun F : SchemeData L => Interp D (LocalOK F.desc) Empty.elim) e).mpr
    exact fallback_passes a few
  have ex : ∃ k, PassesAt S D k := ⟨j,ok⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ => Nat.find_min' ex⟩

def ScanIndex (b : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | s+1 => match ScanIndex b s with
    | none => if b s then some s else none
    | some i => some i

theorem scan_index {S : ℕ → SchemeData L} {b : ℕ → Bool}
    (test : ∀ i, b i = true ↔ PassesAt S D i) (s : ℕ) :
    (ScanIndex b s = none ∧ ∀ i < s, ¬ PassesAt S D i) ∨
    ∃ i < s, ScanIndex b s = some i ∧ FirstPass S D i := by
  induction s with
  | zero => exact Or.inl ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ s ih =>
    rw [ScanIndex]
    rcases ih with ⟨e,h⟩|⟨i,u,e,h⟩
    · rw [e]
      by_cases g : b s = true
      · exact Or.inr ⟨s,by omega,by simp [g],(test s).mp g,fun j t =>
          le_of_not_gt fun lt => h j lt t⟩
      refine Or.inl ⟨by simp [g],?_⟩
      intro i lt p
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with u|rfl
      · exact h i u p
      exact g ((test _).mpr p)
    exact Or.inr ⟨i,by omega,by rw [e],h⟩

theorem scan_halts [Finite X] (S : ℕ → SchemeData L) (a : Fits L w)
    (covers : ∀ n, ∃ i, S i = ProductScheme a n)
    {b : ℕ → Bool} (test : ∀ i, b i = true ↔ PassesAt S D i) :
    ∃ j, FirstPass S D j ∧ ∀ s > j, ScanIndex b s = some j := by
  obtain ⟨j,h⟩ := direct_termination S a covers D
  refine ⟨j,h,?_⟩
  intro s g
  rcases scan_index test s with ⟨_,bad⟩|⟨i,_,e,t⟩
  · exact (bad j g h.1).elim
  exact e.trans (congrArg some (first_pass_unique t h))

abbrev SchemeColors (F : SchemeData L) := LocalPalette F.desc
abbrev SchemeVertex (F : SchemeData L) (D : StructureOn L X) :=
  Vertex F.labels (QNode F.desc.book D)

def SharedReader (S : ℕ → SchemeData L) (k : ℕ) :
    GraphReader L (IndexPalette (fun i : Fin (k+1) => SchemeColors (S i))) :=
  CombinedReader (List.finRange (k+1)) fun i => LocalReader (S i).desc

def IndexedHost (S : ℕ → SchemeData L) (D : StructureOn L X) (i : Fin (k+1)) :
    Facts (IndexPalette (fun j : Fin (k+1) => SchemeColors (S j))) Unit Empty
      (SchemeVertex (S i) D) :=
  FlagHost (S := fun j : Fin (k+1) => SchemeColors (S j)) i
    (BuiltHost (S i).desc D) Vertex.marker

theorem prefix_reader (S : ℕ → SchemeData L) (i : Fin (k+1))
    (ok : PassesAt S D i) :
    CorrectGraph (IndexedHost S D i) (SharedReader S k) D (LocalPoint (S i).desc D) :=
  guarded_reader (S := fun j : Fin (k+1) => SchemeColors (S j)) _ i (List.mem_finRange i)
    (BuiltHost (S i).desc D) Vertex.marker (fun j => LocalReader (S j).desc)
    (local_decode _ ((local_ok _ _).mp ok))

theorem prefix_sparse (S : ℕ → SchemeData L) (k : ℕ) (h : LadderBook L) (r : ℕ) :
    ∃ n, ∀ (X : Type) (D : StructureOn L X), Gamma h X D →
      ∀ i : Fin (k+1), PassesAt S D i → ¬ CliqueMinor ((IndexedHost S D i).binary ()) r n := by
  choose b _ ban using fun i : Fin (k+1) => passing_sparse (S i).desc h r
  exact ⟨univ.sup b,fun _ _ mem i ok bad =>
    ban i _ _ mem ok (minor_order (le_sup (mem_univ i)) bad)⟩

theorem search_prefix (S : ℕ → SchemeData L) (h : LadderBook L)
    (uniform : ∀ X D, Gamma h X D → PassesAt S D k)
    (mem : Gamma h X D) :
    ∃ i : Fin (k+1), FirstPass S D i ∧
      CorrectGraph (IndexedHost S D i) (SharedReader S k) D (LocalPoint (S i).desc D) := by
  classical
  have ex : ∃ i, PassesAt S D i := ⟨_,uniform _ _ mem⟩
  let j : Fin (k+1) := ⟨Nat.find ex,Nat.lt_succ_of_le (Nat.find_min' ex (uniform _ _ mem))⟩
  exact ⟨j,⟨Nat.find_spec ex,fun _ => Nat.find_min' ex⟩,prefix_reader S j (Nat.find_spec ex)⟩

end SparseFO
