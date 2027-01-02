module
public import SparseFO.RackSeriesRate

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {K : Structures L} {k : ℕ}
    (a : Fits L (k+2)) (h : WiredBounds L) (d j : ℕ)

abbrev childPrices := stepPrices (rackWiring a j).data (piecePrices h)

abbrev RateLevel (k : ℕ) :=
  ∀ (L : ℕ → Type) [ShelfKeys L], Fits L (k+1) → WiredBounds L → ℕ → ℕ

def RateLaw (run : RackLevel k) (price : RateLevel k) :=
  ∀ (L : ℕ → Type) [ShelfKeys L] (a : Fits L (k+1)) (K : Structures L)
    (h : WiredBounds L) (d : ℕ), (∀ X D, K X D → Finite X) → Controls K h →
      PricedRack a (run _ a) K d (price _ a h d)

def childSpace :=
  let T := rackTags a j
  letI := extensionKeys L T
  let b := lower_fits (T := T) a
  let l := nextPrecision 1 d
  rateSub 1 (vertexRate a (piecePrices h) l) (vertexRate b (piecePrices (childPrices a h j)) l)

theorem child_space (fin : ∀ X D, K X D → Finite X) (ok : Controls K h) :
    let T := rackTags a j
    letI := extensionKeys L T
    let b := lower_fits (T := T) a
    ∀ m (D : InputFamily L (m+1)), PiecesOf K _ (inputFamily D) →
      ∀ H : RackFor (UniversalSchedule a) m j,
      Stamped (UniversalSchedule a) (prefixReduct (openNext D)) j H →
      ∀ u : RackOutput b (H.size+1), Represents b (rackChild D H) u →
      (u.2.size:ℝ)+1 ≤ childSpace a h d j*((↑(m+1:ℕ):ℝ)+2)^(1+tolerance d) := by
  intro T b m D mem H st u r
  let _ := extensionKeys L T
  let l := nextPrecision 1 d
  let g := childPrices a h j
  let J := afterTag (UniversalSchedule a) K j
  have q : Controls J g := child_bounds h fin ok
  have v := stamp_rate b (piecePrices g) l
    (numerical_memory _ (piece_prices g q after_finite) (after_member mem st)) r
  rw [Nat.cast_add_one,show (H.size:ℝ)+1+2 = H.size+3 by ring] at v
  have s := old_rate a (piecePrices h) l (piece_prices h ok fin) mem st
  have z := rate_sub (k := 1) (D := vertexRate b (piecePrices g) l) (y := (u.2.size:ℝ)+3)
    d le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) (m+1)]) (by positivity) s
    (by rw [Nat.cast_one]; exact v)
  rw [Nat.cast_one] at z
  exact (show (u.2.size:ℝ)+1 ≤ u.2.size+3 by linarith).trans z

def childTime (price : RateLevel k) :=
  let T := rackTags a j
  letI := extensionKeys L T
  let b := lower_fits (T := T) a
  let l := nextPrecision (k+3) d
  rateSub (k+3) (vertexRate a (piecePrices h) l) (price _ b (childPrices a h j) l)

theorem child_time (fin : ∀ X D, K X D → Finite X) (ok : Controls K h)
    {run : RackLevel k} {price : RateLevel k} (ih : RateLaw run price) :
    let T := rackTags a j
    letI := extensionKeys L T
    let b := lower_fits (T := T) a
    ∀ m (D : InputFamily L (m+1)), PiecesOf K _ (inputFamily D) →
      ∀ H : RackFor (UniversalSchedule a) m j,
      Stamped (UniversalSchedule a) (prefixReduct (openNext D)) j H →
      ∃ u t, run _ b _ (rackChild D H) u t ∧ Represents b (rackChild D H) u ∧
        (t:ℝ) ≤ childTime a h d j price*((↑(m+1:ℕ):ℝ)+2)^((k:ℝ)+3+tolerance d) := by
  intro T b m D mem H st
  let _ := extensionKeys L T
  let l := nextPrecision (k+3) d
  let g := childPrices a h j
  let J := afterTag (UniversalSchedule a) K j
  have q : Controls J g := child_bounds h fin ok
  obtain ⟨u,t,r,o,v⟩ := ih _ b J g l after_finite q _ _ (after_member mem st)
  rw [Nat.cast_add_one,show (H.size:ℝ)+1+2 = H.size+3 by ring] at v
  have s := old_rate a (piecePrices h) l (piece_prices h ok fin) mem st
  have z := rate_sub (k := k+3) (D := price _ b g l) (y := (t:ℝ))
    d (by omega) (by linarith [Nat.cast_nonneg (α := ℝ) (m+1)]) (by positivity) s
    (by rw [Nat.cast_add,Nat.cast_ofNat]; exact v)
  rw [Nat.cast_add k 3,Nat.cast_ofNat] at z
  exact ⟨u,t,r,o,z⟩

end SparseFO
