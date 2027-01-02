module
public import SparseFO.EmittedCalls

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {P Z U : Type} {J : ∀ Y : Type, (Y → Y → Prop) → Prop}

theorem through_calls (nd : NowhereDense J) (f : RealFO L P Empty)
    (q : GraphQuestion (U ⊕ P) 0) {δ : ℝ} (d : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z V : Type) [Finite V] (D : StructureOn L Z)
      (G : Facts U Unit Empty V) (z : Z → V), ReadsThrough D G z f q →
      J _ (G.binary ()) → Simple (G.binary ()) →
      EmittedCalls D f (C*(1+Nat.card V:ℝ)^(2+δ)) (C*(1+Nat.card V:ℝ)^(1+δ)) := by
  obtain ⟨answer,cost⟩ := compiled_evaluator q (by decide)
  obtain ⟨C,c,t⟩ := cost _ (subgraph_sparse nd) δ d
  refine ⟨C,c,?_⟩
  intro Z V _ D G z read g h
  let _ := Fintype.ofFinite V
  let n := Fintype.card V
  let e := (Fintype.equivFin V).symm
  let E := indexedEdge e G
  have m : SubgraphFamily J _ E := ⟨_,_,e.toEmbedding,g,fun _ _ a => a⟩
  have s : Simple E := ⟨fun _ => h.1 _,fun _ _ => h.2 _ _⟩
  let marks := fun M : P → Finset Z => indexedMarks e (markedHost G z M)
  let run := fun M => (addressRun q s (marks M) Fin.elim0,assignmentTime q s (marks M))
  obtain ⟨pre,scan⟩ := t n E m s
  rw [Nat.card_eq_fintype_card,add_comm (1:ℝ)]
  refine ⟨buildTime q s,run,
    ⟨n,E,s,_,q,marks,rfl,lifted_copies e G z read.1,fun _ => rfl⟩,
    pre,fun M => ⟨?_,scan _⟩⟩
  have u := indexed_truth e (markedHost G z M) q Fin.elim0
  rw [show e ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → V) from funext fun i => i.elim0] at u
  exact (answer n E s (marks M) Fin.elim0).trans (u.trans (read.2 M))

theorem raise_calls {D : StructureOn L Z} {f : RealFO L P Empty} {a b c d : ℝ}
    (t : EmittedCalls D f a b) (u : a ≤ c) (v : b ≤ d) : EmittedCalls D f c d := by
  obtain ⟨w,run,g,h,k⟩ := t
  exact ⟨w,run,g,h.trans u,fun M => ⟨(k M).1,(k M).2.trans v⟩⟩

theorem resize_calls {D : StructureOn L Z} {f : RealFO L P Empty} {C M N x ε : ℝ}
    (pos : 0 < ε) (c : 0 ≤ C) (m : 0 ≤ M) (one : 1 ≤ N) (nn : 0 ≤ x)
    (sz : x ≤ M*N^(1+innerSlack 2 ε))
    (t : EmittedCalls D f (C*x^(2+innerSlack 2 ε)) (C*x^(1+innerSlack 2 ε))) :
    EmittedCalls D f (C*M^(2+innerSlack 2 ε)*N^(2+ε)) (C*M^(1+innerSlack 2 ε)*N^(1+ε)) := by
  obtain ⟨d,h⟩ := inner_slack (by norm_num : (1:ℝ) ≤ 2) pos
  exact raise_calls t
    (host_substitution m c d (by norm_num) (h 2 (by norm_num) le_rfl) one nn sz le_rfl)
    (host_substitution m c d le_rfl (h 1 le_rfl (by norm_num)) one nn sz le_rfl)

end
end SparseFO
