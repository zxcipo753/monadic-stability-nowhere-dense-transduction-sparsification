module
public import SparseFO.TemplateActions
public import SparseFO.LeafDecoder

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO

variable {X C : Type} {k d n : ℕ}

def LabelSlice (I : IncTest X k) (j : Fin k) : Rel 2 X := fun v => I (v 0) (j,v 1)

/-- Close the original graph and its finite palette under FO definitions
and re-use of previous toggles. Copies are indexed by their tags.
Label eligibility can be conjoined into both incidences. -/
inductive TemplateFact (E : X → X → Prop) (col : X → C) : {n : ℕ} → Rel n X → Prop where
  | graph : TemplateFact E col (BinaryGraph E)
  | mark (p : C → Prop) : TemplateFact E col (n := 1) (fun v => p (col (v 0)))
  | read {L : ℕ → Type} {m : ℕ} (D : StructureOn L X)
      (old : ∀ n a, TemplateFact E col (D n a)) (q : Bare L (Fin m)) :
      TemplateFact E col (Interp D q)
  | toggle {k : ℕ} (R : X → X → Prop) (I J : IncTest X k)
      (base : TemplateFact E col (BinaryGraph R))
      (left : ∀ j, TemplateFact E col (LabelSlice I j))
      (right : ∀ j, TemplateFact E col (LabelSlice J j)) :
      TemplateFact E col (BinaryGraph (fun x y => ¬ (R x y ↔ Predicts I J x y)))

theorem slice_action {I : IncTest X k} {e : Equiv.Perm X}
    (h : ∀ j, Automorphism (LabelSlice I j) e) : Carries e I :=
  fun x j y => h j ![x,y]

theorem template_action {E : X → X → Prop} {col : X → C} {R : Rel n X}
    (h : TemplateFact E col R) {e : Equiv.Perm X}
    (graph : ∀ x y, E (e x) (e y) ↔ E x y) (marks : ∀ x, col (e x) = col x) :
    Automorphism R e := by
  induction h with
  | graph => exact fun v => graph _ _
  | mark p => exact fun v => iff_of_eq (congrArg p (marks (v 0)))
  | read D _ q ih => exact fun v => formula_action (D := D) (e := e) ih q _ (fun i => i.elim) v
  | toggle R I J _ _ _ a b c =>
    intro v
    exact not_congr (iff_congr (a v) (carries_prediction (slice_action b) (slice_action c) _ _))

structure TemplateSize where
  bits : ℕ
  rounds : ℕ
  copies : ℕ
  bound : ℕ
  positive : 0 < bound

abbrev PaletteOf (t : TemplateSize) := Fin t.bits → Bool
abbrev Incidences (t : TemplateSize) (d : ℕ) :=
  Fin t.rounds → IncTest (WordTwins d) t.copies

def LegalRounds (t : TemplateSize) (col : WordTwins d → PaletteOf t) (I : Incidences t d) :=
  ∀ i, (∀ j, TemplateFact TwinEdge col (LabelSlice (I i) j)) ∧ ¬ RectangleOf (I i) t.bound

theorem legal_incidences {t : TemplateSize} {col : WordTwins d → PaletteOf t}
    {I : Incidences t d} (g : LegalRounds t col I) : ∀ i, MarkedIncidence col t.bound (I i) :=
  fun i => ⟨incidence_twins col fun _ a b =>
    slice_action (fun j => template_action ((g i).1 j) a b),(g i).2⟩

def Defeats (d : ℕ) (t : TemplateSize) :=
  ∀ col : WordTwins d → PaletteOf t, ∀ I J : Incidences t d,
    LegalRounds t col I → LegalRounds t col J → Ladder (FinalBit TwinEdge I J) 2

theorem template_cutoff (t : TemplateSize) : ∃ N : ℕ, ∀ d, N ≤ d → Defeats d t := by
  obtain ⟨n,h⟩ := exists_nat_gt (2*(2+Real.sqrt 2)^(RemovalCost t.rounds t.copies t.bound))
  refine ⟨Fintype.card (PaletteOf t)*t.bound + n + 1,?_⟩
  intro d hd col I J a b
  by_contra low
  have g := removal_bound col (by omega : Fintype.card (PaletteOf t)*t.bound < d)
    t.positive I J (legal_incidences a) (legal_incidences b) low
  have le : (n : ℝ) ≤ d := by exact_mod_cast (show n ≤ d by omega)
  exact (not_lt_of_ge (le.trans g)) h

theorem finite_templates (A : Type) [Finite A] (t : A → TemplateSize) :
    ∃ d, 3 ≤ d ∧ WordClass (WordTwins d) (BinaryGraph TwinEdge) ∧ ∀ a, Defeats d (t a) := by
  let _ := Fintype.ofFinite A
  choose n hn using fun a => template_cutoff (t a)
  let d := max 3 (univ.sup n)
  have hd : 3 ≤ d := le_max_left _ _
  exact ⟨d,hd,word_member hd,fun a => hn a d
    (le_trans (le_sup (f := n) (mem_univ a)) (le_max_right _ _))⟩

theorem removal_obstruction :
    MonadicallyStable WordClass ∧
    (∀ X R, WordClass X R → Finite X ∧ Simple (WordAdjacent R) ∧
      Ladder (WordAdjacent R) 2 ∧ ¬ Ladder (WordAdjacent R) 3) ∧
    (∀ (A : Type) [Finite A] (t : A → TemplateSize), ∃ d, 3 ≤ d ∧
      WordClass (WordTwins d) (BinaryGraph TwinEdge) ∧ ∀ a, Defeats d (t a)) ∧
    NowhereDense DirectHosts ∧
    ∀ X R, WordClass X R → ∃ (Y : Type) (_ : Finite Y) (G : Y → Y → Prop),
      DirectHosts Y G ∧ Simple G ∧
      ∃ (m : Marks 1 1 Y) (e : X ≃ {z // Holds (BinaryGraph G) m LeafDomain (fun _ => z)}),
        ∀ a : Fin 2 → X, Test (BinaryGraph G) m LeafDecoder (e (a 0)).val (e (a 1)).val ↔ R a :=
  ⟨word_blowups_stable,fun _ _ => class_height,finite_templates,hosts_sparse,fun _ _ => direct_read⟩

end SparseFO
