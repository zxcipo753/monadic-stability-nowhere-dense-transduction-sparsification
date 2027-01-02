module
public import SparseFO.WindowGrids

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {P : BoxTest} {t b n i j x y : ℕ}

def CleanSpan (s : Finset ℕ) (x y : ℕ) := ∀ z ∈ s, x ≤ z → z ≤ y → False

theorem largest_gap (s : Finset ℕ) (jn : j < n) (hj : j ∉ s) :
    ∃ l r, l ≤ j ∧ j ≤ r ∧ r < n ∧ CleanSpan s l r ∧
      ∀ x y, x ≤ j → j ≤ y → y < n → CleanSpan s x y → l ≤ x ∧ y ≤ r := by
  let L := (range n).filter fun z => z ≤ j ∧ CleanSpan s z j
  let R := (range n).filter fun z => j ≤ z ∧ CleanSpan s j z
  have g : CleanSpan s j j := fun z h a c => hj (le_antisymm a c ▸ h)
  have a : L.Nonempty := ⟨j,mem_filter.mpr ⟨mem_range.mpr jn,le_rfl,g⟩⟩
  have c : R.Nonempty := ⟨j,mem_filter.mpr ⟨mem_range.mpr jn,le_rfl,g⟩⟩
  obtain ⟨_,u,h⟩ := mem_filter.mp (min'_mem L a)
  obtain ⟨e,v,w⟩ := mem_filter.mp (max'_mem R c)
  refine ⟨_,_,u,v,mem_range.mp e,?_,?_⟩
  · intro z hz l r
    exact (le_total z j).elim (h z hz l) (fun t => w z hz t r)
  intro x y f d yn t
  exact ⟨min'_le _ _ (mem_filter.mpr ⟨mem_range.mpr (f.trans_lt jn),f,
      fun z hz u l => t z hz u (l.trans d)⟩),
    le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr yn,d,fun z hz v r => t z hz (f.trans v) r⟩)⟩

theorem fine_pierce (h : ¬ Congested P b t i x y) :
    ∃ a : Finset ℕ, a.card ≤ t ∧
      Pierces b (fun l r => P (b*i+l) (b*i+r) (b*x) (Tip b y)) a :=
  pierce_windows fun u v p => h ⟨u,v,p⟩

theorem left_offsets (w : Widens P) {s : Finset ℕ}
    (h : Pierces n (Congested P b t i) s) (j : ℕ) :
    ∃ a : Finset ℕ, a.card ≤ t ∧ ∀ x y l, x ≤ j → j ≤ y → y < n → CleanSpan s x y →
      l < b → P (b*i+l) (b*i+l) (b*x) (Tip b y) → l ∈ a := by
  by_cases e : j < n ∧ j ∉ s
  · obtain ⟨p,q,u,v,r,c,g⟩ := largest_gap s e.1 e.2
    have no : ¬ Congested P b t i p q := by
      intro z
      obtain ⟨l,m,f,d⟩ := h p q (u.trans v) r z
      exact c l m f d
    obtain ⟨a,k,d⟩ := fine_pierce no
    refine ⟨a,k,?_⟩
    intro x y l xj jy yn t lb z
    obtain ⟨m,f⟩ := g x y xj jy yn t
    obtain ⟨l',hl',u',v'⟩ := d l l le_rfl lb
      (w _ _ _ _ _ _ _ _ le_rfl le_rfl (Nat.mul_le_mul_left b m) (tip_mono b f) z)
    exact le_antisymm v' u' ▸ hl'
  exact ⟨∅,by simp,fun _ _ _ l r d g => (e ⟨r.trans_lt d,fun q => g j q l r⟩).elim⟩

theorem right_offsets {s : Finset ℕ} (h : Pierces n (Congested (AcrossBoxes P) b t j) s)
    (i : ℕ) :
    ∃ a : Finset ℕ, a.card ≤ t ∧ ∀ l r, i < n → i ∉ s → l ≤ r → r < b →
      P (b*i) (Tip b i) (b*j+l) (b*j+r) → ∃ z ∈ a, l ≤ z ∧ z ≤ r := by
  by_cases g : i < n ∧ i ∉ s
  · have no : ¬ Congested (AcrossBoxes P) b t j i i := by
      intro e
      obtain ⟨z,m,u,v⟩ := h i i le_rfl g.1 e
      exact g.2 (le_antisymm v u ▸ m)
    obtain ⟨a,c,p⟩ := fine_pierce no
    exact ⟨a,c,fun l r _ _ => p l r⟩
  exact ⟨∅,by simp,fun _ _ p q => (g ⟨p,q⟩).elim⟩

theorem batch_bounds (p : 0 < b) (x : ℕ) : b*(x/b) ≤ x ∧ x ≤ Tip b (x/b) := by
  have := Nat.mod_lt x p
  have := Nat.mod_add_div x b
  unfold Tip; omega

theorem batch_index (p : 0 < b) (h : x < b*n) : x/b < n :=
  (Nat.div_lt_iff_lt_mul p).mpr (by rwa [mul_comm])
  
theorem batch_point (p : 0 < b) (xy : x ≤ y) (l : x/b ≤ j) (r : j ≤ y/b) :
    ∃ z < b, x ≤ b*j+z ∧ b*j+z ≤ y := by
  have h := (tip_mono b l)
  have g := Nat.mul_le_mul_left b r
  have := batch_bounds p x
  have := batch_bounds p y
  unfold Tip at *
  exact ⟨x-b*j,by omega,by omega,by omega⟩

end
end SparseFO
