module
public import SparseFO.CopyLimit
public import SparseFO.Diagrams

@[expose] public section
open Function Filter
open scoped Classical
namespace SparseFO

variable {X Y : TrialStage → Type} {U : Ultrafilter TrialPlace} {c p : ℕ}

def LateTwo (i j : ℕ) := PairEnv (Late i) (Late j)

theorem late_mono {i j : ℕ} (lt : i < j) : StrictMono (LateTwo i j) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro t
  rw [Subsingleton.elim t (0 : Fin 1)]
  exact Sum.Lex.inr_lt_inr_iff.mpr lt

theorem late_cmp (law : IndexLaw U) (i j : ℕ) :
    Mean U (fun w => w.pos (Late i) ≤ w.pos (Late j)) ↔ i ≤ j := by
  have inc (k l : ℕ) (lt : k < l) : Mean U (fun w => w.pos (Late k) < w.pos (Late l)) :=
    (law.order _ (late_mono lt)).mono fun _ h => h (show (0 : Fin 2) < 1 by decide)
  rcases lt_trichotomy i j with h|rfl|h
  · exact iff_of_true ((inc i j h).mono fun _ t => le_of_lt t) h.le
  · exact iff_of_true (Eventually.of_forall fun _ => le_rfl) le_rfl
  exact iff_of_false ((mean_neg U _).mp ((inc j i h).mono fun _ t => not_le_of_gt t)) h.not_ge

abbrev StepGraph (Y : TrialStage → Type) := ∀ s, Y s → Y s → Prop
abbrev StageRows (Y : TrialStage → Type) := ∀ s : TrialStage, Fin s.2 → Y s

def LimitRow (U : Ultrafilter TrialPlace) (r : StageRows Y) (i : ℕ) : HistAmbient Y U :=
  LiftPoint U fun w => r w.stage (w.pos (Late i))

noncomputable def LimitEdge (U : Ultrafilter TrialPlace) (E : StepGraph Y) :=
  Across U (Y := FamilyAt Y) (fun w => E w.stage)

theorem row_distance (E : StepGraph Y) (r : StageRows Y) (law : IndexLaw U)
    {i j k l : ℕ} (ij : i < j) (kl : k < l) (n : ℕ) :
    Within (LimitEdge U E) (fun _ => True) (LimitRow U r i) n (LimitRow U r j) ↔
    Within (LimitEdge U E) (fun _ => True) (LimitRow U r k) n (LimitRow U r l) := by
  have t (a b : ℕ) := across_within (U := U) (Y := FamilyAt Y) (E := fun w => E w.stage)
    (P := fun _ _ => True) (Q := fun _ => True) (fun _ => (mean_const U _).symm)
    (fun w => r w.stage (w.pos (Late a))) (fun w => r w.stage (w.pos (Late b))) n
  exact (t i j).trans ((law.same _ _ (late_mono ij) (late_mono kl)
    (fun s v => Within (E s) (fun _ => True) (r s (v 0)) n (r s (v 1)))).trans (t k l).symm)

theorem forest_contradiction {V : Type} (E : StepGraph Y) (r : StageRows Y) (law : IndexLaw U)
    (simple : ∀ s, Simple (E s)) (large : ∀ s, NoReturn (E s) s.2)
    (π : V → HistAmbient Y U) {M : Marks c p V} {f : FO 2 c p 2} {a b : ℕ → Fin c × V}
    (lad : ∀ i j, Test (BinaryGraph (Blown (LimitEdge U E) π)) M f (a i) (b j) ↔ i ≤ j)
    (rows : ∀ i, π (a i).2 = LimitRow U r i) : False := by
  have s : Simple (LimitEdge U E) := across_simple (Y := FamilyAt Y)
    (E := fun w => E w.stage) fun w => simple _
  have t : ∀ n, NoReturn (LimitEdge U E) n := across_tree (Y := FamilyAt Y)
    (E := fun w => E w.stage) fun n => (stage_large law n).mono fun w h z x y p q g =>
      large w.stage z x y p q (within_longer g h.le)
  let F := fun x => RegionOf (LimitEdge U E) (fun _ => True) (π x)
  have div : Divides (Blown (LimitEdge U E) π) F := by
    refine ⟨fun _ => False,fun _ => False,fun x y =>
      ⟨fun e => Or.inl ⟨step_region (P := fun _ => True) s trivial trivial e,e⟩,?_⟩⟩
    rintro (⟨_,h⟩|⟨h,_⟩|⟨h,_⟩) <;> first | exact h | contradiction
  let W := Ultrafilter.of (atTop : Filter ℕ)
  have top : (W : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨Z,h⟩ := sector_concentration div lad W top
  obtain ⟨i,hi⟩ := h.exists
  obtain ⟨j,hj,gt⟩ := (h.and ((eventually_gt_atTop i).filter_mono top)).exists
  have w : π (a i).2 ∈ F (a j).2 := by
    rw [hj,← hi]; exact at_center trivial
  obtain ⟨n,d⟩ := w
  rw [rows,rows] at d
  apply no_bounded_rows (z := LimitRow U r 0) (n := n) s t lad W top
  refine ((eventually_gt_atTop 0).filter_mono top).mono fun k hk => ?_
  rw [rows]
  exact (row_distance E r law gt hk n).mp d

end SparseFO
