module
public import SparseFO.PrefixBinary

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {T U P : Type}
    (R : GraphReader L T) (S : GraphReader (StepSymbol L T) U)
    (f : RealFO L P Empty)

def StepAnswer (q : GraphQuestion (U ⊕ P) 0) {Q : ℕ} (g : Installed (U ⊕ P) Q) :=
  ∀ {X Y Z : Type} (D : StructureOn L (Option X)) (G : Facts T Unit Empty Y) (p : X → Y),
    CorrectGraph G R (prefixReduct D) p →
    ∀ (H : Facts U Unit Empty Z) (z : Option Y → Z), CorrectGraph H S (stepModel D G p) z →
    ∀ {n} (e : Fin n ≃ Z) (s : Simple (indexedEdge e H)) (M : P → Finset (Option X)),
    let a := indexedMarks e (markedHost H z (stepMarks p M))
    (writeQuestion q (g n (indexedEdge e H) s)).out a Fin.elim0 = true ↔
      RealSat D f M Empty.elim

def StepRate (q : GraphQuestion U 0) {Q : ℕ} (g : Installed U Q)
    (K : ∀ X : Type, (X → X → Prop) → Prop) (ε : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → ∀ s : Simple E,
    let H := FreshRun E (3*Radius Q) univ
    let W := orderedVolume s (Radius Q) n H
    let b := writeQuestion q (g n E s)
    (∃ v, AccessTree s (Radius Q) H W v ∧
      (indexedCharge n (v+b.writes):ℝ) ≤ C*((n:ℝ)+1)^(2+ε)) ∧
    ∀ a, (indexedCharge n (answerSteps (g n E s) a):ℝ) ≤ C*((n:ℝ)+1)^(1+ε)

/-- The new formula and the whole family of array evaluators depend
only on the two readers and the question. In particular they are
unchanged across all choices of the interval marks. -/
theorem extension_evaluation :
    ∃ (q : GraphQuestion (U ⊕ P) 0) (Q : ℕ) (g : Installed (U ⊕ P) Q),
      (∀ n E s, FitsRows (g n E s) univ true) ∧ StepAnswer R S f q g ∧ ∀ K, NowhereDense K → ∀ ε : ℝ, 0 < ε → StepRate q g K ε := by
  obtain ⟨q,t⟩ := decoded_sentence S (stepFormula R f)
  obtain ⟨Q,g,fit,w,h⟩ := indexed_evaluation q (by decide)
  refine ⟨q,Q,g,fit,?_,h⟩
  intro X Y Z D G p b H z c n e s M a
  have u := indexed_truth e (markedHost H z (stepMarks p M)) q Fin.elim0
  rw [show e ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Z) from funext fun i => i.elim0] at u
  exact (w _ _ s a _).trans (u.trans ((t c _).trans (step_sentence D G p R b f M)))

variable {X Y : Type}

def smallInputs (D : StructureOn L (Option X)) (G : Facts T Unit Empty Y)
    (p : X → Y) (M : P → Finset (Option X)) :=
  markedHost (smallGraph D G p) id (stepMarks p M)

theorem binary_evaluation (b : ∀ n, L n → n ≤ 2) :
    ∃ (q : GraphQuestion (SmallTags L T ⊕ P) 0) (Q : ℕ) (g : Installed (SmallTags L T ⊕ P) Q),
    (∀ n E s, FitsRows (g n E s) univ true) ∧
    ∀ K, NowhereDense K → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {X Y : Type} (D : StructureOn L (Option X)) (G : Facts T Unit Empty Y) (p : X → Y),
      CorrectGraph G R (prefixReduct D) p → K _ (G.binary ()) → Simple (G.binary ()) →
      ∀ {n} (e : Fin n ≃ Option Y),
        let E := indexedEdge e (smallGraph D G p)
        ∃ s : Simple E,
          let code := g n E s
          let H := FreshRun E (3*Radius Q) univ
          let W := orderedVolume s (Radius Q) n H
          (∃ v, AccessTree s (Radius Q) H W v ∧
            (indexedCharge n (v+(writeQuestion q code).writes):ℝ) ≤ C*((n:ℝ)+1)^(2+ε)) ∧
          ∀ M,
            let a := indexedMarks e (smallInputs D G p M)
            ((writeQuestion q code).out a Fin.elim0 = true ↔ RealSat D f M Empty.elim) ∧
            (indexedCharge n (answerSteps code a):ℝ) ≤ C*((n:ℝ)+1)^(1+ε) := by
  obtain ⟨q,Q,g,fit,t,h⟩ := extension_evaluation R (smallReader L T) f
  refine ⟨q,Q,g,fit,?_⟩
  intro K nd ε pos
  obtain ⟨C,c,v⟩ := h _ (isolate_sparse nd) ε pos
  refine ⟨C,c,?_⟩
  intro X Y D G p r m u n e E
  have j := isolate_simple u
  have s : Simple E := ⟨fun _ => j.1 _,fun _ _ => j.2 _ _⟩
  have mem : SubgraphFamily (IsolateFamily K) _ E :=
    ⟨_,addIsolate (G.binary ()),e.toEmbedding,⟨Y,_,m,rfl⟩,fun _ _ x => x⟩
  obtain ⟨pre,scan⟩ := v n E mem s
  exact ⟨s,pre,fun M => ⟨t D G p r _ _ (binary_step b D G p) e s M,scan _⟩⟩

end
end SparseFO
