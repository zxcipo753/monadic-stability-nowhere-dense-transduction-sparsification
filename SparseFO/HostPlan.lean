module
public import SparseFO.HostTable

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {T P : Type} {K : ∀ X : Type, (X → X → Prop) → Prop}

def hasTables (p : RealFO L P Empty) (q : GraphQuestion (T ⊕ P) 0) (Q : ℕ)
    {X Y : Type} (D : StructureOn L X) (G : Facts T Unit Empty Y) (f : X → Y)
    {n : ℕ} (e : Fin n ≃ Y) (space work : ℝ) :=
  ∃ (s : Simple (indexedEdge e G)) (W : ℕ → ℕ) (g : MarkProgram n Q (T ⊕ P)),
    OrderedTree s (Radius Q) (FreshRun (indexedEdge e G) (3*Radius Q) univ) W ∧
    (W 1 : ℝ) ≤ space ∧ (arrayWork g n : ℝ) ≤ work ∧
    (∀ x₀ a, columnSteps x₀ g univ a ≤ 3*arrayWork g n) ∧
    ∀ M, finishQuestion q g (indexedMarks e (markedHost G f M)) = true ↔
      RealSat D p M Empty.elim

theorem tables_mono {p : RealFO L P Empty} {q : GraphQuestion (T ⊕ P) 0} {Q : ℕ}
    {X Y : Type} {D : StructureOn L X} {G : Facts T Unit Empty Y} {f : X → Y}
    {n : ℕ} {e : Fin n ≃ Y} {a b d r : ℝ} (h : hasTables p q Q D G f e a b)
    (u : a ≤ d) (v : b ≤ r) : hasTables p q Q D G f e d r := by
  obtain ⟨s,W,g,t,m,l,run,y⟩ := h
  exact ⟨s,W,g,t,m.trans u,l.trans v,run,y⟩

theorem host_plan (nd : NowhereDense K) (R : GraphReader L T) (p : RealFO L P Empty)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ (q : GraphQuestion (T ⊕ P) 0) (Q : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ {X Y : Type} (D : StructureOn L X) (G : Facts T Unit Empty Y) (f : X → Y),
        CorrectGraph G R D f → K Y (G.binary ()) → Simple (G.binary ()) →
        ∀ {n : ℕ} (e : Fin n ≃ Y), hasTables p q Q D G f e
          (C*((n:ℝ)+1)^(2+ε)) (C*((n:ℝ)+1)^(1+ε)) := by
  obtain ⟨q,ok⟩ := decoded_sentence R p
  obtain ⟨Q,C,c,h⟩ := question_tables (subgraph_sparse nd) q pos
  refine ⟨q,Q,C,c,?_⟩
  intro X Y D G f good mem simple n e
  have a : SubgraphFamily K _ (indexedEdge e G) :=
    ⟨_,_,e.toEmbedding,mem,fun _ _ t => t⟩
  have s : Simple (indexedEdge e G) :=
    ⟨fun _ => simple.1 _,fun _ _ => simple.2 _ _⟩
  obtain ⟨W,g,t,b,w,run,y⟩ := h _ _ a s
  refine ⟨s,W,g,t,b,w,run,fun M => (y _).trans ?_⟩
  apply (indexed_truth e (markedHost G f M) q Fin.elim0).trans
  rw [show e ∘ (@Fin.elim0 (Fin n)) = Fin.elim0 from funext fun i => i.elim0]
  exact ok good M

end
end SparseFO
