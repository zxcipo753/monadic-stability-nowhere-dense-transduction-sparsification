module
public import SparseFO.OutputMatrix

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {X : Type} {k r b : ℕ}
    {G : SchemeData L} [SchemeWiring G] [DecidableEq X] {n : ℕ}
    (c : SymbolIndex L) (H : FiniteTable X) (l : LayoutCode G.slots)
    (e : CandidateOrder G.tags G.slots X n)

abbrev keptGenerated := KeptRow (matrixRows e (generatedMatrix c H l e))

def generatedBits := matrixBits H e (generatedMatrix c H l e)

theorem generated_first (x : X) :
    FirstRow (matrixRows e (generatedMatrix c H l e)) (matrixIndex e x) = true := by
  rw [matrix_equal]
  exact real_row_first G.desc c H l e x

def generatedPoint (x : X) : Vertex G.labels (keptGenerated c H l e) :=
  .base ⟨matrixIndex e x,generated_first c H l e x⟩

theorem generated_host (pass : Passing G.desc (SuppliedData c H))
    (ban : ¬ CliqueMinor ((BuiltHost G.desc (SuppliedData c H)).binary ()) r b) :
    let T := generatedBits c H l e
    let F := GraphHost (ReadBits T)
    CorrectGraph F (LocalReader G.desc) (SuppliedData c H) (generatedPoint c H l e) ∧
    Simple (F.binary ()) ∧ ¬ CliqueMinor (F.binary ()) r b ∧
    (∀ u x, MarkBit T u x = true ↔ F.unary u x) ∧
    (∀ x y, EdgeBit T x y = true ↔ F.binary () x y) := by
  obtain ⟨_,u,v,t⟩ := generated_valid c H l e pass ban
  exact ⟨u,v,t,mark_bit _,edge_bit _⟩

def noRows (G : SchemeData L) (f : L 0 → Bool) :
    BitTables (G.tags ⊕ G.marks) G.labels (L 0) Empty :=
  ⟨fun _ x => x.elim,fun _ x => x.elim,f⟩

def emptyInput (f : L 0 → Bool) : StructureOn L Empty
  | 0,u,_ => f u = true
  | _+1,_,v => (v 0).elim

theorem generated_empty (S : ℕ → SchemeData L) (k : ℕ) (f : L 0 → Bool) (r : ℕ) :
    let M := GraphHost (ReadBits (noRows (S 0) f))
    CorrectGraph (FlagHost (S := fun i : Fin (k+2) => SchemeColors (WithEmpty S i)) 0 M
      Vertex.marker) (SharedReader (WithEmpty S) (k+1)) (emptyInput f) Empty.elim ∧
    Simple (M.binary ()) ∧ ¬ CliqueMinor (M.binary ()) r 2 := by
  let T := ReadBits (noRows (S 0) f)
  refine ⟨?_,graph_simple T,(empty_host T r).2⟩
  apply guarded_reader (S := fun i : Fin (k+2) => SchemeColors (WithEmpty S i))
    _ 0 (List.mem_finRange _) (GraphHost T) Vertex.marker
    (fun i => LocalReader (WithEmpty S i).desc)
  refine ⟨fun x => x.elim,?_,?_⟩
  · intro y
    apply (graph_domain T (.inl (S 0).desc.book.real) y).trans
    exact ⟨fun ⟨x,_⟩ => x.elim,fun ⟨x,_⟩ => x.elim⟩
  rintro (_|n) u v
  · have eq : (Empty.elim : Empty → Vertex (S 0).labels Empty) ∘ v =
        Vertex.base ∘ (Fin.elim0 : Fin 0 → Empty) := funext fun i => i.elim0
    change Sat (GraphHost T) (Compile (.bit u)) (Empty.elim ∘ v) ↔ f u = true
    rw [eq]
    exact compile_correct T (.bit u) Fin.elim0
  exact (v 0).elim

end SparseFO
