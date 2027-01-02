module
public import SparseFO.LocalizeScript

@[expose] public section
open Function Finset
namespace SparseFO
variable {P J I : Type} {q k Q i j : ℕ} {U V : Finset ℕ}

structure ChildScript (f : J → Ink P) (R : ReplyBits J k Q) (q : ℕ)
    (U : Finset ℕ) (p : PatchTest P k) where
  body : GTest (Frozen J k Q)
  tree : TestScript ColorSource q U body
  law : ∀ B, frozenReplies f B Q = readReplies R → ∀ a, Full body (residualCanvas f B Q) a ↔ p B a

variable {f : J → Ink P} {R : ReplyBits J k Q} {p g : PatchTest P k}

def childCongr (h : ChildScript f R q U p)
    (e : ∀ B, frozenReplies f B Q = readReplies R → ∀ a, p B a ↔ g B a) : ChildScript f R q U g := by
  obtain ⟨T,b,t⟩ := h
  exact ⟨_,b,fun B r a => (t B r a).trans (e B r a)⟩

def childWiden (h : ChildScript f R q U p) (s : U ⊆ V) : ChildScript f R q V p := by
  obtain ⟨T,b,t⟩ := h; exact ⟨_,.enlarge s b,t⟩

def childNeg (h : ChildScript f R q U p) :
    ChildScript f R q U (fun B a => ¬ p B a) := by
  obtain ⟨T,b,t⟩ := h; exact ⟨_,.neg b,fun B r a => not_congr (t B r a)⟩

def childAnd (h : ChildScript f R q U p) (v : ChildScript f R q U g) :
    ChildScript f R q U (fun B a => p B a ∧ g B a) := by
  obtain ⟨T,b,t⟩ := h; obtain ⟨Y,d,u⟩ := v
  exact ⟨_,jointScript b d,fun B r a => and_congr (t B r a) (u B r a)⟩

def childOr (h : ChildScript f R q U p) (v : ChildScript f R q U g) :
    ChildScript f R q U (fun B a => p B a ∨ g B a) :=
  childCongr (childNeg (childAnd (childNeg h) (childNeg v))) (by intros; tauto)

def childAll [Fintype I] [DecidableEq I] {u : I → PatchTest P k} (h : ∀ i, ChildScript f R q U (u i)) :
    ChildScript f R q U (fun B a => ∀ i, u i B a) := by
  exact ⟨_,.all (F := fun i => (h i).body) (fun i => (h i).tree),
    fun B r a => forall_congr' fun i => (h i).law B r a⟩

def childSome [Fintype I] [DecidableEq I] {u : I → PatchTest P k} (h : ∀ i, ChildScript f R q U (u i)) :
    ChildScript f R q U (fun B a => ∃ i, u i B a) :=
  childCongr (childNeg (childAll (u := fun i B a => ¬ u i B a)
    (fun i => childNeg (h i)))) (by intros; simp)

def childBit (u : Frozen J k Q) (z : Fin k) :
    ChildScript f R q U (fun B _ => freezeColumn f B u (B.gone z)) :=
  ⟨_,constantScript _ (R u z = true),fun _ r _ =>
    iff_of_eq (congrFun (congrFun r.symm u) z)⟩

def childMark (h : i ∈ U) (u : Frozen J k Q) :
    ChildScript f R q U (fun B a => freezeColumn f B u (a i)) :=
  ⟨_,.enlarge (singleton_subset_iff.mpr h) (.mark (A := fun W => W.color u) ⟨u,rfl⟩),
    fun _ _ _ => Iff.rfl⟩

def childOne (ρ : ℕ → Option (Fin k)) (i : ℕ) (u : Frozen J k Q) :
    ChildScript f R q (freeAfter ρ {i}) (fun B a => freezeColumn f B u (restored B ρ a i)) := by
  unfold restored
  cases e : ρ i with
  | none => exact childMark (frozen_free (by simp) e) _
  | some z => exact childBit _ z

def childPair (ρ : ℕ → Option (Fin k)) (i j : ℕ)
    (d : ∀ B : Patch P k, B.G.X → B.G.X → Prop)
    (u : Fin k → Frozen J k Q)
    (sym : ∀ B x y, d B x y ↔ d B y x)
    (eq : ∀ B z x, freezeColumn f B (u z) x ↔ d B x (B.gone z))
    (b : ChildScript f R q {i,j} (fun B a => d B (a i) (a j))) :
    ChildScript f R q (freeAfter ρ {i,j})
      (fun B a => d B (restored B ρ a i) (restored B ρ a j)) := by
  unfold restored
  cases e : ρ i <;> cases g : ρ j
  · exact childWiden b (insert_subset (frozen_free (by simp) e)
      (singleton_subset_iff.mpr (frozen_free (by simp) g)))
  · rename_i z
    exact childCongr (childMark (frozen_free (by simp) e) (u z)) (fun B _ _ => eq B z _)
  · rename_i z
    exact childCongr (childMark (frozen_free (by simp) g) (u z))
      (fun B _ _ => (eq B z _).trans (sym B _ _))
  rename_i y z
  exact childCongr (childBit (u z) y) (fun B _ _ => eq B _ _)

def childDistance {d : ℕ} (span : d ≤ Span q) (le : q ≤ Q) (i j : ℕ) :
    ChildScript f R q {i,j} (fun B a => Within B.G.E B.part (a i) d (a j)) := by
  have lim := span.trans (span_mono le)
  let via : Fin k → Fin (d+1) → PatchTest P k := fun z t B a =>
    Within B.G.E B.part (a i) t.val (B.gone z) ∧
    Within B.G.E B.part (a j) (d-t.val) (B.gone z)
  have h (z t) : ChildScript f R q {i,j} (via z t) :=
    childAnd (childMark (by simp) (.ball z ⟨t.val,by omega⟩))
      (childMark (by simp) (.ball z ⟨d-t.val,by omega⟩))
  have w : ChildScript f R q {i,j} (fun B a =>
      Within B.G.E (fun y => B.part y ∧ y ∉ removedSet B) (a i) d (a j)) :=
    ⟨_,.dist span,fun _ _ _ => Iff.rfl⟩
  refine childCongr (childOr w (childSome (u := fun z B a => ∃ t, via z t B a)
    (fun z => childSome (h z)))) ?_
  intro B _ a
  rw [saved_distance (P := B.part) B.G.simple (removedSet B)]
  exact or_congr Iff.rfl (removed_some B (fun y => ∃ t : Fin (d+1),
    Within B.G.E B.part (a i) t.val y ∧ Within B.G.E B.part (a j) (d-t.val) y)).symm

end SparseFO
