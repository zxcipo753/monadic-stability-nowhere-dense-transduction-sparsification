module
public import SparseFO.FrozenPalette

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {P J I : Type} {q k Q i j : ℕ} {U V : Finset ℕ}

abbrev PatchTest (P : Type) (k : ℕ) := ∀ B : Patch P k, (ℕ → B.G.X) → Prop

/-- A single formula for all clusters with the indicated answers on
deleted points. In particular, the child formula does not contain a
predicate whose name or interpretation is chosen by looking at a graph. -/
def FrozenTest (f : J → Ink P) (R : RepliesAt J k Q) (q : ℕ) (U : Finset ℕ) (p : PatchTest P k) :=
  ∃ T, Budget (InputInk (Frozen J k Q)) q U T ∧
    ∀ B, frozenReplies f B Q = R → ∀ a, Full T (residualCanvas f B Q) a ↔ p B a

variable {f : J → Ink P} {R : RepliesAt J k Q} {p g : PatchTest P k}

theorem frozen_congr (h : FrozenTest f R q U p)
    (e : ∀ B, frozenReplies f B Q = R → ∀ a, p B a ↔ g B a) : FrozenTest f R q U g := by
  obtain ⟨T,b,t⟩ := h
  exact ⟨_,b,fun B r a => (t B r a).trans (e B r a)⟩

theorem frozen_sub (h : FrozenTest f R q U p) (s : U ⊆ V) : FrozenTest f R q V p := by
  obtain ⟨T,b,t⟩ := h; exact ⟨_,.enlarge s b,t⟩

theorem frozen_neg (h : FrozenTest f R q U p) :
    FrozenTest f R q U (fun B a => ¬ p B a) := by
  obtain ⟨T,b,t⟩ := h; exact ⟨_,.neg b,fun B r a => not_congr (t B r a)⟩

theorem frozen_and (h : FrozenTest f R q U p) (v : FrozenTest f R q U g) :
    FrozenTest f R q U (fun B a => p B a ∧ g B a) := by
  obtain ⟨T,b,t⟩ := h; obtain ⟨Y,d,u⟩ := v
  exact ⟨_,budget_and b d,fun B r a => and_congr (t B r a) (u B r a)⟩

theorem frozen_or (h : FrozenTest f R q U p) (v : FrozenTest f R q U g) :
    FrozenTest f R q U (fun B a => p B a ∨ g B a) :=
  frozen_congr (frozen_neg (frozen_and (frozen_neg h) (frozen_neg v))) (by intros; tauto)

theorem frozen_all [Finite I] {u : I → PatchTest P k} (h : ∀ i, FrozenTest f R q U (u i)) :
    FrozenTest f R q U (fun B a => ∀ i, u i B a) := by
  unfold FrozenTest at h
  choose T b t using h
  exact ⟨_,.all b,fun B r a => forall_congr' fun i => t i B r a⟩

theorem frozen_some [Finite I] {u : I → PatchTest P k} (h : ∀ i, FrozenTest f R q U (u i)) :
    FrozenTest f R q U (fun B a => ∃ i, u i B a) :=
  frozen_congr (frozen_neg (frozen_all (u := fun i B a => ¬ u i B a)
    (fun i => frozen_neg (h i)))) (by intros; simp)

theorem frozen_bit (u : Frozen J k Q) (z : Fin k) :
    FrozenTest f R q U (fun B _ => freezeColumn f B u (B.gone z)) :=
  ⟨_,budget_constant _ (R u z),fun _ r _ =>
    iff_of_eq (congrFun (congrFun r.symm u) z)⟩

theorem frozen_mark (h : i ∈ U) (u : Frozen J k Q) :
    FrozenTest f R q U (fun B a => freezeColumn f B u (a i)) :=
  ⟨_,.enlarge (singleton_subset_iff.mpr h) (.mark (M := fun W => W.color u) ⟨u,rfl⟩),
    fun _ _ _ => Iff.rfl⟩

theorem frozen_free {ρ : ℕ → Option (Fin k)} (h : i ∈ U) (e : ρ i = none) :
    i ∈ freeAfter ρ U := mem_filter.mpr ⟨h,by simp [e]⟩

theorem frozen_one (ρ : ℕ → Option (Fin k)) (i : ℕ) (u : Frozen J k Q) :
    FrozenTest f R q (freeAfter ρ {i}) (fun B a => freezeColumn f B u (restored B ρ a i)) := by
  unfold restored
  cases e : ρ i with
  | none => exact frozen_mark (frozen_free (by simp) e) _
  | some z => exact frozen_bit _ z

theorem frozen_pair (ρ : ℕ → Option (Fin k)) (i j : ℕ)
    (d : ∀ B : Patch P k, B.G.X → B.G.X → Prop)
    (u : Fin k → Frozen J k Q)
    (sym : ∀ B x y, d B x y ↔ d B y x)
    (eq : ∀ B z x, freezeColumn f B (u z) x ↔ d B x (B.gone z))
    (b : FrozenTest f R q {i,j} (fun B a => d B (a i) (a j))) :
    FrozenTest f R q (freeAfter ρ {i,j})
      (fun B a => d B (restored B ρ a i) (restored B ρ a j)) := by
  unfold restored
  cases e : ρ i <;> cases g : ρ j
  · exact frozen_sub b (insert_subset (frozen_free (by simp) e)
      (singleton_subset_iff.mpr (frozen_free (by simp) g)))
  · rename_i z
    exact frozen_congr (frozen_mark (frozen_free (by simp) e) (u z)) (fun B _ _ => eq B z _)
  · rename_i z
    exact frozen_congr (frozen_mark (frozen_free (by simp) g) (u z))
      (fun B _ _ => (eq B z _).trans (sym B _ _))
  rename_i y z
  exact frozen_congr (frozen_bit (u z) y) (fun B _ _ => eq B _ _)

theorem frozen_distance {d : ℕ} (span : d ≤ Span q) (le : q ≤ Q) (i j : ℕ) :
    FrozenTest f R q {i,j} (fun B a => Within B.G.E B.part (a i) d (a j)) := by
  have lim := span.trans (span_mono le)
  let via : Fin k → Fin (d+1) → PatchTest P k := fun z t B a =>
    Within B.G.E B.part (a i) t.val (B.gone z) ∧
    Within B.G.E B.part (a j) (d-t.val) (B.gone z)
  have h (z t) : FrozenTest f R q {i,j} (via z t) :=
    frozen_and (frozen_mark (by simp) (.ball z ⟨t.val,by omega⟩))
      (frozen_mark (by simp) (.ball z ⟨d-t.val,by omega⟩))
  have w : FrozenTest f R q {i,j} (fun B a =>
      Within B.G.E (fun y => B.part y ∧ y ∉ removedSet B) (a i) d (a j)) :=
    ⟨_,.dist span,fun _ _ _ => Iff.rfl⟩
  refine frozen_congr (frozen_or w (frozen_some (u := fun z B a => ∃ t, via z t B a)
    (fun z => frozen_some (h z)))) ?_
  intro B _ a
  rw [saved_distance (P := B.part) B.G.simple (removedSet B)]
  exact or_congr Iff.rfl (removed_some B (fun y => ∃ t : Fin (d+1),
    Within B.G.E B.part (a i) t.val y ∧ Within B.G.E B.part (a j) (d-t.val) y)).symm

end
end SparseFO
