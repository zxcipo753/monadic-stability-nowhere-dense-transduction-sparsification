module
public import SparseFO.FirstSuccess

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Encodable (Σ n, L n)] (c : SymbolIndex L)
    (h : LadderBook L) (z : ℕ → FormulaCode)

def AvailableCodes := ∃ s k, runCodes c (QueryReplies h) z s = some k

def stopCode (e : AvailableCodes c h z) := firstSome (runCodes c (QueryReplies h) z) e

def resultCode (e : AvailableCodes c h z) :=
  (runCodes c (QueryReplies h) z (stopCode c h z e)).getD 0

theorem result_hit (e : AvailableCodes c h z) :
    runCodes c (QueryReplies h) z (stopCode c h z e) = some (resultCode c h z e) := by
  obtain ⟨k,t,_⟩ := first_some _ e
  change runCodes c (QueryReplies h) z (stopCode c h z e) = some k at t
  rw [resultCode,t]
  rfl

theorem result_sound (e : AvailableCodes c h z) (X : Type) (D : StructureOn L X)
    (m : Gamma h X D) (x : X) :
    ¬ CodeSat (NumberedModel c D x) (z (resultCode c h z e)) [] := by
  have bad := stage_sound (generatedRules c) (QueryReplies h) z (result_hit c h z e)
  rw [generated_model] at bad
  exact fun t => bad ⟨X,NumberedModel c D x,by rw [numbered_model]; exact printed_contains m,t⟩

theorem result_replay (e : AvailableCodes c h z) (g : LadderBook L) (f : AvailableCodes c g z)
    (u : SameReplies h g (stopCode c h z e)) :
    stopCode c h z e = stopCode c g z f ∧ resultCode c h z e = resultCode c g z f := by
  have same (i) (le : i ≤ stopCode c h z e) :
      runCodes c (QueryReplies h) z i = runCodes c (QueryReplies g) z i := by
    apply stage_replay
    have sub : StageLimit i ≤ StageLimit (stopCode c h z e) :=
      Finset.sup_le fun j hj => le_sup (f := fun t => ProbeBound (Nat.unpair t).2)
        (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hj) (Nat.succ_le_succ le)))
    exact fun _ l => u _ (lt_of_lt_of_le l sub)
  have eq := first_some_replay _ _ e f same
  refine ⟨eq,?_⟩
  unfold resultCode
  rw [same _ le_rfl,show stopCode c h z e = stopCode c g z f from eq]

variable [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)] {w : ℕ} (a : Fits L w)

theorem cutoff_exists : AvailableCodes c h (counterCodes c a) := by
  obtain ⟨s,k,t,_⟩ := effective_cutoff c a h
  exact ⟨s,k,t⟩

def Cutoff := resultCode c h (counterCodes c a) (cutoff_exists c h a)

theorem cutoff_valid (X : Type) (D : StructureOn L X) (m : Gamma h X D) :
    PassesAt (UniversalSchedule a) D (Cutoff c h a) := by
  obtain ⟨x⟩ := m.1
  have t := result_sound c h _ (cutoff_exists c h a) X D m x
  have p : CodeSat (NumberedModel c D x) (generatedPrefix c a (Cutoff c h a)) [] := not_not.mp t
  have u := (wired_sentence c (NumberedModel c D x)
    (wireOK (wireSchedule a (Cutoff c h a)).data)).mp p
  rw [numbered_model] at u
  exact u

variable (G : SchemeData L) [d : SchemeWiring G] (r : ℕ)

theorem minor_search_exists : AvailableCodes c h (generatedMinor c G r) := by
  obtain ⟨s,k,t,_⟩ := effective_exclusion c h G r
  exact ⟨s,k,t⟩

def MinorLimit := resultCode c h (generatedMinor c G r) (minor_search_exists c h G r)

theorem limit_valid (X : Type) (D : StructureOn L X) (m : Gamma h X D)
    (ok : Interp D (LocalOK G.desc) Empty.elim) :
    ¬ CliqueMinor ((BuiltHost G.desc D).binary ()) r (MinorLimit c h G r + 2) := by
  have := m.1
  obtain ⟨x⟩ := m.1
  intro bad
  apply result_sound c h _ (minor_search_exists c h G r) X D m x
  apply (wired_sentence c _ (p := BadOrder G.desc r (MinorLimit c h G r + 2))
    (.conj (wireOK d.data) (wireMinor d.data r _))).mpr
  rw [numbered_model]
  exact ⟨ok,(host_minor_test G.desc D r _).mpr bad⟩

end SparseFO
