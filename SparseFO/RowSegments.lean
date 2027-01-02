module
public import SparseFO.IntervalMergers

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X C : Type} {n k t a : ℕ} {F : X → X → C} {p : X → ℕ}
  {s : Finset ℕ}

abbrev Segments (t : ℕ) := Fin (RowBudget t + 1) × Bool
def SegmentOf (c : s.card ≤ RowBudget t) (j : ℕ) : Segments t :=
  (⟨(s.filter (· < j)).card,Nat.lt_succ_of_le ((card_filter_le _ _).trans c)⟩,decide (j ∈ s))

theorem uncut_span (c : s.card ≤ RowBudget t) {l r : ℕ} (d : l < r)
    (e : SegmentOf c l = SegmentOf c r) : CleanSpan s l r := by
  have g : (s.filter (· < l)).card = (s.filter (· < r)).card := congrArg (fun z => z.1.val) e
  have h : l ∈ s ↔ r ∈ s := by
    have := congrArg Prod.snd e
    simpa [SegmentOf] using this
  have no (z) (hz : z ∈ s) (u : l ≤ z) (v : z < r) : False := by
    apply g.not_lt
    exact card_lt_card ⟨fun i m => mem_filter.mpr ⟨(mem_filter.mp m).1,
      lt_trans (mem_filter.mp m).2 d⟩,
      fun b => u.not_gt (mem_filter.mp (b (mem_filter.mpr ⟨hz,v⟩))).2⟩
  intro z hz u v
  rcases v.eq_or_lt with rfl|b
  · exact no l (h.mpr hz) le_rfl d
  exact no _ hz u b

def QuietAt (F : X → X → C) (k : ℕ) (p : X → ℕ) (a j : ℕ) :=
  ¬ MatrixBox F k p a a j j

def SegmentDomain (F : X → X → C) (k : ℕ) (p : X → ℕ) (a : ℕ)
    (c : s.card ≤ RowBudget t) (q : Segments t) :=
  {y | QuietAt F k p a (p y) ∧ SegmentOf c (p y) = q}

theorem quiet_segment (c : s.card ≤ RowBudget t) (h : Pierces n (MatrixBox F k p a a) s)
    (pn : ∀ x, p x < n) (l : 2 ≤ k) (q : Segments t) :
    ¬ RichCell F (SliceAt p a a) (SegmentDomain F k p a c q) k := by
  intro rich
  obtain ⟨y,hy⟩ := (rich_occupied rich l).2
  let A := (range n).filter fun j => QuietAt F k p a j ∧ SegmentOf c j = q
  have g : A.Nonempty := ⟨p y,mem_filter.mpr ⟨mem_range.mpr (pn y),hy⟩⟩
  have span : SegmentDomain F k p a c q ⊆ SliceAt p (A.min' g) (A.max' g) := by
    intro z m
    have b : p z ∈ A := mem_filter.mpr ⟨mem_range.mpr (pn z),m⟩
    exact ⟨min'_le _ _ b,le_max' _ _ b⟩
  have box : MatrixBox F k p a a (A.min' g) (A.max' g) := rich_mono (Set.Subset.refl _) span rich
  obtain ⟨_,z,u⟩ := mem_filter.mp (min'_mem A g)
  obtain ⟨e,_,v⟩ := mem_filter.mp (max'_mem A g)
  rcases (min'_le _ _ (max'_mem A g)).eq_or_lt with d|d
  · exact z (by rw [d] at box ⊢; exact box)
  obtain ⟨j,m,b,r⟩ := h _ _ d.le (mem_range.mp e) box
  exact uncut_span c d (u.trans v.symm) j m b r

theorem tiny_code [Finite X] {U V : Set X} (pos : 0 < k)
    (no : ¬ RichCell F U V k) :
    ∃ f : X → Fin k, ∀ x z, x ∈ U → z ∈ U → f x = f z → ∀ y ∈ V, F x y = F z y := by
  let word := fun x : ↥U => fun y : ↥V => F x.val y.val
  let A := ↥(Set.range word)
  have fin : Finite A := Set.finite_range _
  let _ := Fintype.ofFinite A
  have bd : Fintype.card A ≤ k := by
    by_contra! bad
    let j : Fin k ↪ A := ⟨(Fintype.equivFin A).symm ∘ Fin.castLE bad.le,
      (Fintype.equivFin A).symm.injective.comp (Fin.castLE_injective bad.le)⟩
    choose b hb using fun i => (j i).property
    exact no (.inr ⟨b,fun i l e => j.injective (Subtype.ext ((hb i).symm.trans (e.trans (hb l))))⟩)
  let f := fun x : X => if h : x ∈ U then
    Fin.castLE bd (Fintype.equivFin A ⟨word ⟨x,h⟩,⟨x,h⟩,rfl⟩) else ⟨0,pos⟩
  refine ⟨f,?_⟩
  intro x z h g e y m
  simp only [f,h,g,↓reduceDIte] at e
  have eq := (Fintype.equivFin A).injective (Fin.castLE_injective bd e)
  exact congrFun (congrArg Subtype.val eq) ⟨y,m⟩

abbrev RowRecord (k t : ℕ) := Segments t → Fin k

theorem row_record [Finite X] (g : LightDivision F k t n p) (l : 2 ≤ k) (e : a < n) :
    ∃ f : X → RowRecord k t, ∀ x z, p x = a → p z = a → f x = f z →
      ∀ y, QuietAt F k p a (p y) → F x y = F z y := by
  obtain ⟨s,c,h⟩ := g.2 a e
  choose u hu using fun q => tiny_code (by omega : 0 < k) (quiet_segment c h g.1 l q)
  refine ⟨fun x q => u q x,?_⟩
  intro x z b d v y m
  exact hu (SegmentOf c (p y)) x z ⟨b.ge,b.le⟩ ⟨d.ge,d.le⟩ (congrFun v _) y ⟨m,rfl⟩

end
end SparseFO
