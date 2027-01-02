module
public import SparseFO.Displays

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {I A B : Type} {F : GraphCode L I A} {W : TrialStage → Type}
  {U : Ultrafilter TrialPlace} {H : ∀ s, StructureOn L (W s)}
  {G : ∀ s, Display F B (H s)} {Z : Display F B (HistoryModel H U)}
  {C : Atlas (HistoryModel H U) (Past W U) Z.sort}

def LateIndex (w : TrialPlace) (right : Bool) := w.pos (Late (if right then 1 else 0))

theorem ordered_indices (law : IndexLaw U) {x y : Blocks} (lt : x < y) :
    Mean U fun w => w.pos x < w.pos y := by
  have yes := law.order _ (prefix_pair_increasing (n := 0) (by omega) lt)
  exact Eventually.mono yes fun _ g => g (show (0 : Fin 2) < 1 by decide)

abbrev PartsOf (G : ∀ s, Display F B (H s)) := ∀ s : TrialStage, Fin s.2 → Nodes (G s) → Prop

def InPart (S : PartsOf G) (d : Bool) (w : TrialPlace) := S w.stage (LateIndex w d)

variable [∀ s, Nonempty (W s)] [Finite A] {P : Type} [Finite P]

/-- If a vertex in a late branch had a name from an initial segment,
the same name and label would occur in another branch. This argument
does not need predetermined choices of paths or their internal tags. -/
theorem branch_outside (law : IndexLaw U) (hc : RealizesCharts Z C)
    (S : PartsOf G) (label : ∀ s i x, S s i x → P)
    (dis : ∀ s i j x (h : S s i x) (g : S s j x), label s i x h = label s j x g → i = j)
    {x : SectionOf G} {z : Nodes Z} (h : RepresentsLimit G Z x z)
    (d : Bool) (inside : Mean U (fun w => InPart S d w (x w))) : OffModel C z := by
  intro base
  obtain ⟨i,a,p,e⟩ := h
  obtain ⟨b,hb,g⟩ := presented_base (past_elementary H U) hc p base
  obtain ⟨n,f,rfl⟩ := past_tuple hb
  let _ : ∀ w : TrialPlace, Nonempty (FamilyAt W w) := fun w => inferInstanceAs (Nonempty (W w.stage))
  let v := fun w : TrialPlace => f w.stage (History n w)
  have test := interp_two (W := FamilyAt W) (D := fun w => H w.stage) U (F.equal i i) a v
  have same := test.mp ((Z.equal i i _ _).mpr ⟨z,p,g⟩)
  let T := fun (color : P) (s : TrialStage) (r : Fin n → Fin s.2) (l k : Fin s.2) =>
    ∃ y, (G s).presents i (f s r) y ∧ ∃ hy : S s (if d then k else l) y,
      label s _ y hy = color
  have some : ∃ color, Mean U (fun w =>
      T color w.stage (History n w) (w.pos (Late 0)) (w.pos (Late 1))) := by
    apply (finite_mean_exists U _).mpr
    apply Eventually.mono (Eventually.and same (Eventually.and e inside))
    intro w hw
    obtain ⟨y,hy,gy⟩ := ((G w.stage).equal i i _ _).mp hw.1
    have ey := (G w.stage).single _ _ _ _ hw.2.1 hy
    subst y
    have sy : S w.stage (if d then w.pos (Late 1) else w.pos (Late 0)) (x w) := by
      cases d <;> exact hw.2.2
    exact ⟨_,x w,gy,sy,rfl⟩
  obtain ⟨color,hit⟩ := some
  have step : Early n < Early (n+1) := Sum.Lex.inl_lt_inl_iff.mpr (Nat.lt_succ_self _)
  have early := (shift_pair law (n := n) (fun j _ => Sum.Lex.inl_lt_inr j 0)
    (show Late 0 < Late 1 from Sum.Lex.inr_lt_inr_iff.mpr (Nat.zero_lt_succ 0))
    (fun _ lt => Sum.Lex.inl_lt_inl_iff.mpr lt) step (T color)).mp hit
  have lt : Mean U (fun w => (if d then w.pos (Early (n+1)) else w.pos (Early n)) <
      (if d then w.pos (Late 1) else w.pos (Late 0))) := by
    cases d
    · exact ordered_indices law (show Early n < Late 0 from Sum.Lex.inl_lt_inr _ _)
    exact ordered_indices law (show Early (n+1) < Late 1 from Sum.Lex.inl_lt_inr _ _)
  obtain ⟨w,⟨y,py,sy,cy⟩,⟨t,pt,st,ct⟩,lt'⟩ := (Eventually.and early (Eventually.and hit lt)).exists
  have eq := (G w.stage).single _ _ _ _ py pt
  subst t
  exact lt'.ne (dis _ _ _ _ sy st (cy.trans ct.symm))

variable [Finite I]

theorem branch_walk (law : IndexLaw U) (hc : RealizesCharts Z C)
    (S : PartsOf G) (label : ∀ s i x, S s i x → P)
    (dis : ∀ s i j x (h : S s i x) (g : S s j x), label s i x h = label s j x g → i = j)
    {x y : SectionOf G} {z t : Nodes Z} (a : RepresentsLimit G Z x z) (b : RepresentsLimit G Z y t)
    (d : Bool) {r : ℕ} (walk : Mean U (fun w =>
      Within (VisibleEdge (G w.stage).graph) (InPart S d w) (x w) r (y w))) :
    Within (VisibleEdge Z.graph) (OffModel C) z r t := by
  have off := branch_outside law hc S label dis b d (Eventually.mono walk fun _ => within_end)
  induction r generalizing t y with
  | zero => exact ⟨(limit_equal a b (Eventually.mono walk fun _ h => h.2)).symm ▸ off,
      limit_equal a b (Eventually.mono walk fun _ h => h.2)⟩
  | succ r ih =>
    let short := fun w : TrialPlace => Within (VisibleEdge (G w.stage).graph) (InPart S d w) (x w) r (y w)
    by_cases small : Mean U short
    · exact Or.inl (ih b small off)
    let step := fun (w : TrialPlace) v =>
      Within (VisibleEdge (G w.stage).graph) (InPart S d w) (x w) r v ∧
      VisibleEdge (G w.stage).graph v (y w)
    have ex (w : TrialPlace) : ∃ v, (∃ t, step w t) → step w v := by
      by_cases h : ∃ t, step w t
      · exact ⟨h.choose,fun _ => h.choose_spec⟩
      exact ⟨y w,fun e => (h e).elim⟩
    choose v hv using ex
    have large : Mean U (fun w => step w (v w)) := by
      apply Eventually.mono (Eventually.and walk ((mean_neg U _).mpr small))
      intro w h
      exact hv w (h.1.resolve_left h.2).2
    obtain ⟨q,hq⟩ := limit_exists G Z v
    have path := Eventually.mono large fun _ h => h.1
    exact Or.inr ⟨off,q,ih hq path
      (branch_outside law hc S label dis hq d (Eventually.mono path fun _ => within_end)),
      limit_edge hq b (Eventually.mono large fun _ h => h.2)⟩

abbrev Centers (G : ∀ s, Display F B (H s)) := ∀ s : TrialStage, Fin s.2 → Nodes (G s)
def AtCenter (c : Centers G) (d : Bool) : SectionOf G := fun w => c w.stage (LateIndex w d)

theorem center_pair (law : IndexLaw U) (hc : RealizesCharts Z C) (c : Centers G) :
    ∃ z t, RepresentsLimit G Z (AtCenter c false) z ∧ RepresentsLimit G Z (AtCenter c true) t ∧
      ImageIndependent (C z) (C t) z.2 t.2 := by
  choose i a p using fun s j => (G s).onto (c s j)
  obtain ⟨z,hz,l,pl⟩ := node_limit G Z (AtCenter c false)
    (fun w => a w.stage (LateIndex w false)) (fun w => ⟨_,p _ _⟩)
  obtain ⟨t,ht,r,pr⟩ := node_limit G Z (AtCenter c true)
    (fun w => a w.stage (LateIndex w true)) (fun w => ⟨_,p _ _⟩)
  exact ⟨z,t,hz,ht,presented_independent (past_elementary H U) hc pl pr
    (late_independent law H a a)⟩

end SparseFO
