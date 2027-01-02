module
public import SparseFO.Transfer
public import SparseFO.SmallHull

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

abbrev TrialStage := StageOf Unit
abbrev TrialPlace := Placement Unit Blocks
abbrev FamilyAt (W : TrialStage → Type) := fun w : TrialPlace => W w.stage
abbrev HistoryMap (W : TrialStage → Type) (n : ℕ) :=
  ∀ s : TrialStage, (Fin n → Fin s.2) → W s
abbrev HistAmbient (W : TrialStage → Type) (U : Ultrafilter TrialPlace) := Ultra U (FamilyAt W)

variable {L : ℕ → Type} {W : TrialStage → Type} {U : Ultrafilter TrialPlace}
  {D : ∀ s, StructureOn L (W s)} {I J : Type}

def Past (W : TrialStage → Type) (U : Ultrafilter TrialPlace) : Set (HistAmbient W U) :=
  {x | ∃ n, ∃ f : HistoryMap W n, LiftPoint U (X := FamilyAt W)
    (fun w => f w.stage (History n w)) = x}

noncomputable abbrev HistoryModel (D : ∀ s, StructureOn L (W s)) (U : Ultrafilter TrialPlace) :=
  LimitModel (W := FamilyAt W) (fun w => D w.stage) U

theorem past_tuple [Finite I] {a : I → HistAmbient W U} (h : InBase (Past W U) a) :
    ∃ n, ∃ f : ∀ s : TrialStage, (Fin n → Fin s.2) → I → W s,
      EmbedTuple U (W := FamilyAt W) (fun w => f w.stage (History n w)) = a := by
  let _ := Fintype.ofFinite I
  change ∀ i, ∃ n, ∃ f : HistoryMap W n, LiftPoint U (X := FamilyAt W)
    (fun w => f w.stage (History n w)) = a i at h
  choose n f hf using h
  let m := univ.sup n
  have le (i) : n i ≤ m := le_sup (f := n) (mem_univ i)
  exact ⟨m,fun s v i => f i s (v ∘ Fin.castLE (le i)),funext hf⟩

variable [∀ s, Nonempty (W s)]

theorem past_formula {R : (I → HistAmbient W U) → Prop}
    (h : Over (HistoryModel D U) (Past W U) R) :
    ∃ n, ∃ F : ∀ s : TrialStage, (Fin n → Fin s.2) → (I → W s) → Prop,
      ∀ a : ∀ w : TrialPlace, I → W w.stage, R (EmbedTuple U (W := FamilyAt W) a) ↔
        Mean U (fun w => F w.stage (History n w) (a w)) := by
  obtain ⟨P,_,f,m,hm,e⟩ := h
  let A := Σ p : P, ↥(m p)
  let a : A → HistAmbient W U := fun i => i.2.val
  obtain ⟨n,b,hb⟩ := past_tuple (a := a) (fun i => hm _ i.2.property)
  let r := fun (s : TrialStage) (v : Fin n → Fin s.2) (p : P) =>
    univ.image fun i : ↥(m p) => b s v ⟨p,i⟩
  have marks (p : P) (x : ∀ w, FamilyAt W w) :
      LiftPoint U x ∈ m p ↔ Mean U (fun w => x w ∈ r w.stage (History n w) p) := by
    let q := fun (i : ↥(m p)) (w : TrialPlace) => b w.stage (History n w) ⟨p,i⟩ = x w
    have eq (i : ↥(m p)) : Mean U (q i) ↔ i.val = LiftPoint U x := by
      have t : LiftPoint U (X := FamilyAt W) (fun w => b w.stage (History n w) ⟨p,i⟩) =
          i.val := congrFun hb ⟨p,i⟩
      exact (lift_equal U _ _).symm.trans (by rw [t])
    have t (w : TrialPlace) : x w ∈ r w.stage (History n w) p ↔ ∃ i, q i w := by simp [r,q]
    rw [mean_congr U t,← finite_mean_exists U q]
    simp [eq]
  refine ⟨n,fun s v => RealSat (D s) f (r s v),fun z => (e _).symm.trans ?_⟩
  let _ : ∀ w : TrialPlace, Nonempty (FamilyAt W w) := fun _ => inferInstanceAs (Nonempty (W _))
  exact limit_truth (D := fun w : TrialPlace => D w.stage) U f m
    (fun w => r w.stage (History n w)) marks z

theorem past_elementary (D : ∀ s, StructureOn L (W s)) (U : Ultrafilter TrialPlace) :
    ElementaryBase (HistoryModel D U) (Past W U) := by
  rintro I _ R hr ⟨a,g⟩
  obtain ⟨n,F,e⟩ := past_formula hr
  rw [← factors_embed U a,e] at g
  have choose_one (s) (v) : ∃ b, (∃ c, F s v c) → F s v b := by
    by_cases h : ∃ c, F s v c
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨fun _ => Classical.ofNonempty,fun t => (h t).elim⟩
  choose b hb using choose_one
  exact ⟨_,fun i => ⟨n,fun s v => b s v i,rfl⟩,
    (e (fun w => b w.stage (History n w))).mpr (Eventually.mono g fun w p => hb _ _ ⟨_,p⟩)⟩

abbrev RowTable (W : TrialStage → Type) (I : Type) := ∀ s : TrialStage, Fin s.2 → I → W s

def Chosen (U : Ultrafilter TrialPlace) (a : RowTable W I) (x : Blocks) :=
  EmbedTuple U (W := FamilyAt W) (fun w => a w.stage (w.pos x))

theorem past_shift (law : IndexLaw U) (a : RowTable W I) (b : RowTable W J)
    {R : (I → HistAmbient W U) → (J → HistAmbient W U) → Prop}
    (h : BinaryOver (HistoryModel D U) (Past W U) R) :
    ∀ᶠ j in atTop, R (Chosen U a (Early j)) (Chosen U b (Late 1)) ↔
      R (Chosen U a (Late 0)) (Chosen U b (Late 1)) := by
  obtain ⟨n,F,e⟩ := past_formula h
  apply (eventually_ge_atTop n).mono
  intro j hj
  let V := fun (x : Blocks) (w : TrialPlace) =>
    Sum.elim (a w.stage (w.pos x)) (b w.stage (w.pos (Late 1)))
  exact (e (V (Early j))).trans ((shift_pair law (n := n)
    (fun _ h => Sum.Lex.inl_lt_inl_iff.mpr (h.trans_le hj)) (Sum.Lex.inl_lt_inr j 1)
    (fun i _ => Sum.Lex.inl_lt_inr i 0) (Sum.Lex.inr_lt_inr_iff.mpr (Nat.zero_lt_succ 0))
    (fun s v i l => F s v (Sum.elim (a s i) (b s l)))).trans (e (V (Late 0))).symm)

theorem late_subbase [Finite I] [Finite J] (law : IndexLaw U)
    (D : ∀ s, StructureOn L (W s)) (a : RowTable W I) (b : RowTable W J)
    {B : Set (HistAmbient W U)} (el : ElementaryBase (HistoryModel D U) B) (sub : B ⊆ Past W U)
    (early : ∀ j, InBase B (Chosen U a (Early j))) :
    IndependentOver (HistoryModel D U) B (Chosen U a (Late 0)) (Chosen U b (Late 1)) := by
  let V := Ultrafilter.of (atTop : Filter ℕ)
  let P := V.map fun j => Chosen U a (Early j)
  have elim (R : (I → HistAmbient W U) → Prop)
      (h : ∀ᶠ j in atTop, R (Chosen U a (Early j))) : Mean P R := by
    simp only [P,Mean,Ultrafilter.coe_map,eventually_map]
    exact h.filter_mono (Ultrafilter.of_le _)
  have trace : Traces (HistoryModel D U) B (Chosen U a (Late 0)) P := by
    refine ⟨elim _ (Eventually.of_forall early),fun R hr => ?_⟩
    have change := past_shift law a b (R := fun x _ => R x) (over_pre (larger_base hr sub) Sum.inl)
    constructor
    · exact fun yes => elim _ (change.mono fun _ t => t.mpr yes)
    intro hit
    obtain ⟨_,g,z⟩ := (Eventually.and (change.filter_mono (Ultrafilter.of_le _)) (show
      ∀ᶠ j in (V : Filter ℕ), R (Chosen U a (Early j)) from by
        simpa only [P,Ultrafilter.coe_map,eventually_map] using hit)).exists
    exact g.mp z
  by_contra fail
  obtain ⟨R,hr,yes,no⟩ := lacks_trace el trace fail
  exact no (elim _ ((past_shift law a b (larger_base hr sub)).mono fun _ g => g.mpr yes))

theorem late_independent [Finite I] [Finite J] (law : IndexLaw U)
    (D : ∀ s, StructureOn L (W s)) (a : RowTable W I) (b : RowTable W J) :
    IndependentOver (HistoryModel D U) (Past W U) (Chosen U a (Late 0)) (Chosen U b (Late 1)) :=
  late_subbase law D a b (past_elementary D U) (Set.Subset.refl _)
    (fun j i => ⟨j+1,fun s v => a s (v (Fin.last j)) i,rfl⟩)

end SparseFO
