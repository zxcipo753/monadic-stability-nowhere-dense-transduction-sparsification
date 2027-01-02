module
public import SparseFO.WindowTransport

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section

/-- Accumulate the cost of just the questions that the replies ask
us to visit. The first component is the increasing list of hits. -/
def windowRun (a : ℕ → ℕ → Bool × ℕ) : ℕ → ℕ → List ℕ × ℕ
  | 0,l =>
    let s := a l (l+1)
    (if s.1 then [l] else [],s.2)
  | h+1,l =>
    let s := a l (l+2^(h+1))
    if s.1 then
      let x := windowRun a h l
      let y := windowRun a h (l+2^h)
      (x.1++y.1,s.2+x.2+y.2)
    else ([],s.2)

theorem window_run (a : ℕ → ℕ → Bool × ℕ) (b : ℕ → ℕ → Bool) {C : ℝ}
    (u : ∀ i j, ((a i j).1 = true ↔ b i j = true) ∧ ((a i j).2:ℝ) ≤ C) (h l : ℕ) :
    (windowRun a h l).1 = (probeTree b h l).1 ∧
    ((windowRun a h l).2:ℝ) ≤ (probeTree b h l).2*C := by
  induction h generalizing l with
  | zero =>
    simp only [windowRun,probeTree,(u _ _).1,Nat.cast_one,one_mul]
    exact ⟨trivial,(u _ _).2⟩
  | succ h ih =>
    simp only [windowRun,probeTree,(u _ _).1]
    split
    · simp only [(ih _).1,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact ⟨trivial,add_le_add (add_le_add (u _ _).2 (ih l).2) (ih _).2⟩
    simpa only [Nat.cast_one,one_mul,true_and] using (u l (l+2^(h+1))).2

variable {L : ℕ → Type} {P X Y Z T : Type} {Q : ℕ} {A B : ℝ}
    {f : RealFO L P Empty} {D : StructureOn L Z}
    {G : Facts T Unit Empty Y} {p : X → Y} {q : GraphQuestion (SmallTags L T ⊕ P) 0}
    {g : Installed (SmallTags L T ⊕ P) Q}

def JustCopies {n : ℕ} {I : Type} (marks : (P → Finset Z) → MarkInput n I) :=
  ∀ j i, (∃ b, ∀ M, marks M j i = b) ∨ (∃ k z, ∀ M, marks M j i = true ↔ z ∈ M k)

theorem mark_copies {n : ℕ} (e : Z ≃ Option X) (z : Fin n ≃ Option Y)
    (H : Facts T Unit Empty Y) (F : StructureOn L (Option X)) (p : X → Y) (u : Injective p) :
    JustCopies (fun M : P → Finset Z => indexedMarks z (smallInputs F H p (pushMarks e M))) := by
  classical
  rintro (j|j) i
  · refine .inl ⟨indexedMarks z (smallGraph F H p) j i, fun M => Bool.eq_iff_iff.mpr ?_⟩
    unfold indexedMarks
    rw [decide_eq_true_eq,decide_eq_true_eq]
    rfl
  have read (M : P → Finset Z) :
      indexedMarks z (smallInputs F H p (pushMarks e M)) (.inr j) i = true ↔
        ∃ x ∈ M j, Option.map p (e x) = z i := by
    unfold indexedMarks
    rw [decide_eq_true_eq]
    change (∃ x ∈ (stepMarks p (pushMarks e M)) j, x = z i) ↔ _
    simp [stepMarks,pushMarks]
    constructor
    · rintro ⟨a,m,t⟩
      exact ⟨e.symm a,m,by simpa⟩
    rintro ⟨x,m,t⟩
    exact ⟨e x,by simpa,t⟩
  by_cases h : ∃ x, Option.map p (e x) = z i
  · obtain ⟨x,w⟩ := h
    refine .inr ⟨j,x,fun M => (read M).trans ?_⟩
    rw [← w]
    simp [(step_inj u).eq_iff]
  refine .inl ⟨false,fun M => Bool.eq_false_iff.mpr ?_⟩
  intro b
  obtain ⟨x,_,t⟩ := (read M).mp b
  exact h ⟨x,t⟩

def FromTables (P Z : Type) (v : ℕ) (run : (P → Finset Z) → Bool × ℕ) :=
  ∃ (n Q : ℕ) (E : Fin n → Fin n → Prop) (s : Simple E) (w : ℕ)
    (I : Type) (q : GraphQuestion I 0) (code : MarkProgram n Q I)
    (marks : (P → Finset Z) → MarkInput n I),
    let H := FreshRun E (3*Radius Q) univ
    let W := orderedVolume s (Radius Q) n H
    let t := writeQuestion q code
    AccessTree s (Radius Q) H W w ∧ FitsRows code univ true ∧
    v = indexedCharge n (w+t.writes) ∧ JustCopies marks ∧
    ∀ M, run M = (t.out (marks M) Fin.elim0,indexedCharge n (answerSteps code (marks M)))

def CallsOn (D : StructureOn L Z) (f : RealFO L P Empty) (A B : ℝ) :=
  ∃ (v : ℕ) (run : (P → Finset Z) → Bool × ℕ), FromTables P Z v run ∧ (v:ℝ) ≤ A ∧
    ∀ M, ((run M).1 = true ↔ RealSat D f M Empty.elim) ∧ ((run M).2:ℝ) ≤ B

theorem small_calls (e : Z ≃ Option X) [Finite Y] (inj : Injective p)
    (fit : ∀ n E s, FitsRows (g n E s) univ true)
    (t : AtSmallHost (pushModel e D) G p f q g A B) : CallsOn D f A B := by
  let _ := Fintype.ofFinite (Option Y)
  let z := (Fintype.equivFin (Option Y)).symm
  obtain ⟨s,⟨v,tree,a⟩,h⟩ := t z
  let E := indexedEdge z (smallGraph (pushModel e D) G p)
  let code := g _ E s
  let u := writeQuestion q code
  let run (M : P → Finset Z) :=
    let m := indexedMarks z (smallInputs (pushModel e D) G p (pushMarks e M))
    (u.out m Fin.elim0,indexedCharge (Fintype.card (Option Y)) (answerSteps code m))
  refine ⟨_,run,?_,a,fun M => ⟨(h _).1.trans (push_empty e D f M),(h _).2⟩⟩
  exact ⟨_,Q,E,s,v,_,q,code,fun M => indexedMarks z (smallInputs (pushModel e D) G p
    (pushMarks e M)),tree,fit _ _ _,rfl,mark_copies e z G _ p inj,fun _ => rfl⟩

theorem execute_window {n} {W : RowTests n} {p : Fin n → Bool}
    {m : ℕ → ℕ → P → Finset Z}
    (test : ∀ i j, RealSat D f (m i j) Empty.elim ↔ rowWindow W p i j = true)
    (u : CallsOn D f A B) :
    ∃ (v : ℕ) (run : (P → Finset Z) → Bool × ℕ), FromTables P Z v run ∧ (v:ℝ) ≤ A ∧
      let t := windowRun (fun i j => run (m i j)) (probeHeight n) 0
      t.1 = (discoverRows W p).1 ∧ (t.2:ℝ) ≤ (discoverRows W p).2*B := by
  obtain ⟨v,run,impl,a,h⟩ := u
  exact ⟨v,run,impl,a,window_run _ _ (fun i j => ⟨(h _).1.trans (test i j),(h _).2⟩) _ _⟩

end
end SparseFO
