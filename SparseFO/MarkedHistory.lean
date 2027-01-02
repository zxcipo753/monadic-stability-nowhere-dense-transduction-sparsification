module
public import SparseFO.ColoredLanguage
public import SparseFO.RowLanguage
public import SparseFO.PointLimits

@[expose] public section
open Filter Function Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {W : TrialStage → Type} {u : Ultrafilter TrialPlace}
    {D : ∀ s, StructureOn L (W s)} {M : Set (HistAmbient W u)}
    [∀ s, Nonempty (W s)]

abbrev Entries (W : TrialStage → Type) := ∀ s : TrialStage, Fin s.2 → W s

def HistoryEntry (u : Ultrafilter TrialPlace) (a : Entries W) (i : Blocks) :=
  LiftPoint u (X := FamilyAt W) (fun w => a w.stage (w.pos i))

theorem late_type (law : IndexLaw u) (a : Entries W) (i j : ℕ)
    (sub : M ⊆ Past W u) :
    ∀ R, Over (HistoryModel D u) M R →
      (R (Point (HistoryEntry u a (Late i))) ↔ R (Point (HistoryEntry u a (Late j)))) := by
  intro R hr
  obtain ⟨n,F,h⟩ := past_formula (larger_base hr sub)
  let v := fun k (w : TrialPlace) => Point (a w.stage (w.pos (Late k)))
  exact (h (v i)).trans ((shift_pair law (n := n)
    (fun k _ => Sum.Lex.inl_lt_inr k i) (Sum.Lex.inr_lt_inr_iff.mpr (Nat.lt_succ_self i))
    (fun k _ => Sum.Lex.inl_lt_inr k j) (Sum.Lex.inr_lt_inr_iff.mpr (Nat.lt_succ_self j))
    (fun s t x _ => F s t (Point (a s x)))).trans (h (v j)).symm)

theorem late_apart (law : IndexLaw u) (a b : Entries W) {i j : ℕ} (lt : i < j)
    (el : ElementaryBase (HistoryModel D u) M) (sub : M ⊆ Past W u)
    (early : ∀ k, HistoryEntry u a (Early k) ∈ M) :
    ApartAt (HistoryModel D u) M (HistoryEntry u a (Late i)) (HistoryEntry u b (Late j)) := by
  apply pair_by_witness el
  intro R hr hit
  obtain ⟨n,F,h⟩ := past_formula (larger_base hr sub)
  let v := fun k (w : TrialPlace) => AtTwo (a w.stage (w.pos k)) (b w.stage (w.pos (Late j)))
  have move := shift_pair law (n := n)
    (fun k _ => Sum.Lex.inl_lt_inr k i) (Sum.Lex.inr_lt_inr_iff.mpr lt)
    (fun k e => Sum.Lex.inl_lt_inl_iff.mpr e) (Sum.Lex.inl_lt_inr n j)
    (fun s t x y => F s t (AtTwo (a s x) (b s y)))
  exact ⟨_,early n,(h (v (Early n))).mpr (move.mp ((h (v (Late i))).mp hit))⟩

variable {P : Type}

theorem colored_clash [∀ n, Countable (L n)] [Finite P]
    (law : IndexLaw u) (m : ∀ s, P → Set (W s)) (a b : Entries W)
    (theory : ComponentTheory (HistoryModel D u))
    (p : Bare (ColorLang L P) TwoRoles)
    (lad : ∀ s i j, AtPair (Colored (D s) (m s)) p (a s i) (b s j) ↔ i ≤ j) :
    False := by
  let A := HistAmbient W u
  let F := HistoryModel D u
  let E := HistoryModel (fun s => Colored (D s) (m s)) u
  let v := Ultrafilter.of (atTop : Filter ℕ)
  let x := HistoryEntry u a (Late 0)
  let y := HistoryEntry u a (Late 2)
  let z := HistoryEntry u b (Late 1)
  let _ : Nonempty A := ⟨x⟩
  let _ : ∀ w : TrialPlace, Nonempty (FamilyAt W w) := fun w => inferInstanceAs (Nonempty (W w.stage))
  have bit (i) : AtPair E p (HistoryEntry u a (Late i)) z ↔ i ≤ 1 := by
    have h := pair_limit (W := FamilyAt W) (fun w => Colored (D w.stage) (m w.stage))
      u p (fun w => a w.stage (w.pos (Late i))) (fun w => b w.stage (w.pos (Late 1)))
    apply h.trans
    simp only [lad]
    rcases lt_trichotomy i 1 with lt|eq|gt
    · exact iff_of_true (Eventually.mono (ordered_indices law
        (show Late i < Late 1 from Sum.Lex.inr_lt_inr_iff.mpr lt)) (fun _ g => g.le)) lt.le
    · subst i
      exact iff_of_true (Eventually.of_forall fun _ => le_rfl) le_rfl
    exact iff_of_false (fun t => by
      obtain ⟨_,le,g⟩ := (Eventually.and t (ordered_indices law
        (show Late 1 < Late i from Sum.Lex.inr_lt_inr_iff.mpr gt))).exists
      exact g.not_ge le) gt.not_ge
  have pos : AtPair E p x z := (bit 0).mpr (by decide)
  have neg : ¬ AtPair E p y z := fun t => (by decide : ¬ 2 ≤ 1) ((bit 2).mp t)
  have ne : x ≠ y := fun e => neg (e ▸ pos)
  let S := Set.range (fun j => HistoryEntry u a (Early j)) ∪ Set.range (fun j => HistoryEntry u b (Early j))
  have sub : S ⊆ Past W u := by
    rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨j+1,fun s t => a s (t (Fin.last j)),rfl⟩
    exact ⟨j+1,fun s t => b s (t (Fin.last j)),rfl⟩
  obtain ⟨B,inc,inside,small,el⟩ := inner_hull F S
    ((Set.countable_range _).union (Set.countable_range _)) (past_elementary D u) sub
  have left (i) : HistoryEntry u a (Early i) ∈ B := inc (Or.inl ⟨i,rfl⟩)
  have right (i) : HistoryEntry u b (Early i) ∈ B := inc (Or.inr ⟨i,rfl⟩)
  have sep : ApartAt F B x y := late_apart law a a (by decide) el inside left
  have l : ApartAt F B x z := late_apart law a b (by decide) el inside left
  have r : ApartAt F B z y := late_apart law b a (by decide) el inside right
  have same : ∀ R, Over E B R → (R (Point x) ↔ R (Point y)) :=
    late_type law a 0 2 inside
  have single (c) (hc : c ∈ B) : x = c ↔ y = c := by
    have fo : Over E B (fun w : Unit → A => w () = c) :=
      ⟨Unit,inferInstance,.mark () (),fun _ => {c},by simpa,fun _ => mem_singleton⟩
    exact same _ fo
  have out : x ∉ B := fun t => ne ((single x t).mp rfl).symm
  have away : y ∉ B := fun t => ne ((single y t).mpr rfl)
  let M := DiagonalAt v '' B
  have base := power_base v el
  obtain ⟨stable,split⟩ := theory (.step .self v)
  have law' := split M base
  have colors : UnaryExtension (PowerModel F v) (PowerModel E v) := by
    have eq : E = Colored F (LimitColors (W := FamilyAt W) (fun w => m w.stage) u) :=
      colored_limit (W := FamilyAt W) (fun w => D w.stage) (fun w => m w.stage) u
    rw [eq,powered_colors]
    exact color_extension _ _
  have data : SwapData (PowerModel F v) (PowerModel E v) M (DiagonalAt v x) (DiagonalAt v y) :=
    ⟨stable,base,law',colors,saturated_power (Ultrafilter.of_le _) E,small.image _,lift_apart v sep⟩
  have swap := swap_probe data (lift_same v same) (diag_out v out) (diag_out v away)
    (lift_apart v l) (law'.sym (lift_apart v r)) p
  have eq (t : A) : AtPair (PowerModel E v) p (DiagonalAt v t) (DiagonalAt v z) ↔
      AtPair E p t z :=
    pair_limit (W := fun _ : ℕ => A) (fun _ => E) v p (fun _ => t) (fun _ => z) |>.trans
      (mean_const _ _)
  exact neg ((eq y).mp (swap.mp ((eq x).mpr pos)))

end SparseFO
