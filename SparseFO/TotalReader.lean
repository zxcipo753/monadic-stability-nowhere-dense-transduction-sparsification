module
public import SparseFO.DirectSearch

@[expose] public section
open Function
namespace SparseFO
variable {L : ℕ → Type} {X : Type} {k : ℕ} (S : ℕ → SchemeData L)

def WithEmpty : ℕ → SchemeData L
  | 0 => S 0
  | n+1 => S n

theorem empty_read (F : SchemeData L) [IsEmpty X] (D : StructureOn L X) :
    CorrectGraph (BuiltHost F.desc D) (LocalReader F.desc) D (LocalPoint F.desc D) := by
  refine ⟨fun x => isEmptyElim x,local_domain F.desc D,?_⟩
  intro n r v
  cases n with
  | zero =>
    apply (compile_correct (LocalFacts F.desc D) (.bit r) (QReal F.desc.book D ∘ v)).trans
    exact iff_of_eq (congrArg (D 0 r) (funext fun j => j.elim0))
  | succ n => exact isEmptyElim (v 0)

theorem palette_finite [Finite (L 0)] (k : ℕ) :
    Finite (IndexPalette (fun i : Fin (k+1) => SchemeColors (S i))) := by
  classical
  have each (i : Fin (k+1)) : Finite (SchemeColors (S i)) := by
    let _ := Fintype.ofFinite (L 0)
    let _ := Fintype.ofFinite (S i).tags
    let _ := Fintype.ofFinite (S i).marks
    let _ := Fintype.ofFinite (S i).labels
    infer_instance
  infer_instance

variable [Finite (PositiveSymbols L)]
theorem total_reader (h : LadderBook L) (uniform : ∀ X D, Gamma h X D → PassesAt S D k)
    (r : ℕ) :
    ∃ n, ∀ (X : Type) [Finite X] (D : StructureOn L X), IsEmpty X ∨ Gamma h X D →
      ∃ i : Fin (k+2), ((IsEmpty X ∧ i = 0) ∨
        (∃ j, FirstPass S D j ∧ i.val = j+1)) ∧
      Finite (SchemeVertex (WithEmpty S i) D) ∧
      Simple ((IndexedHost (WithEmpty S) D i).binary ()) ∧
      CorrectGraph (IndexedHost (WithEmpty S) D i) (SharedReader (WithEmpty S) (k+1))
        D (LocalPoint (WithEmpty S i).desc D) ∧
      ¬ CliqueMinor ((IndexedHost (WithEmpty S) D i).binary ()) r n := by
  obtain ⟨n,ban⟩ := prefix_sparse (WithEmpty S) (k+1) h r
  refine ⟨max 2 n,?_⟩
  intro X _ D mem
  rcases mem with e|m
  · let i : Fin (k+2) := 0
    let F := (WithEmpty S i).desc
    have : IsEmpty (QNode F.book D) :=
      ⟨fun x => isEmptyElim ((code_onto F.book x).choose F.book.first)⟩
    refine ⟨i,.inl ⟨e,rfl⟩,finite_host F D,graph_simple (LocalFacts F D),?_,
      fun bad => (empty_host (LocalFacts F D) r).2 (minor_order (le_max_left _ _) bad)⟩
    exact guarded_reader (S := fun j : Fin (k+2) => SchemeColors (WithEmpty S j)) _ i
      (List.mem_finRange i) (BuiltHost F D) Vertex.marker
      (fun j => LocalReader (WithEmpty S j).desc) (empty_read _ D)
  obtain ⟨j,a,_⟩ := search_prefix S h uniform m
  let i := j.succ
  have ok : PassesAt (WithEmpty S) D i := a.1
  exact ⟨i,.inr ⟨j,a,rfl⟩,finite_host _ D,graph_simple (LocalFacts (WithEmpty S i).desc D),
    prefix_reader _ i ok,fun bad => ban X D m i ok (minor_order (le_max_right _ _) bad)⟩

end SparseFO
