module
public import SparseFO.SiteTables

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m : ℕ} {S : Finset (Fin n)} {v : Vector Bool n}

def maskWord (S : Finset (Fin n)) : BitStore :=
  #[((List.finRange n).map fun i => decide (i ∈ S)).toArray]

def siteCode (b : ℕ) := SiteOp.prepare (.read 0) (throughRadii b)

theorem mask_word (S : Finset (Fin n)) :
    ShowsSet (MaskOp.eval n (maskWord S) (.read 0)) S := by
  intro i
  simp [MaskOp.eval,vector_read,readStore,rowRead,maskWord]

variable {g : BitStore} {E : Fin n → Fin n → Prop}

theorem site_value (e : ShowsGraph g E) (S : Finset (Fin n)) (b r : ℕ)
    (l : r ≤ b) (x y : Fin n) :
    ((siteCode b).eval n g (maskWord S)).bit r x y = rankBall E S r x y :=
  site_bits e (mask_word S) b r l x y

theorem site_price (e : ShowsGraph g E) (a : S.Nonempty) (Q b : ℕ) :
    (siteCode b).steps n g (maskWord S) + 1 ≤ 16*siteVisits E S Q b := by
  have c : 1 ≤ S.card := card_pos.mpr a
  have l : S.card ≤ n := by simpa using card_le_univ S
  have j : n+1 ≤ (n+1)*S.card := Nat.le_mul_of_pos_right _ c
  have k : S.card*(1+S.card) ≤ (n+1)*S.card := by
    rw [mul_comm S.card]; exact Nat.mul_le_mul_right _ (by omega)
  have d : S.card+1 ≤ (n+1)*S.card := le_trans (by omega) j
  have r := Nat.mul_le_mul_left (b+1) d
  have u := Nat.le_mul_of_pos_left ((n+1)*S.card) (by omega : 0 < b+1)
  have t : n*(S.card+1) ≤ 2*((n+1)*S.card) := by
    rw [mul_add,mul_one]
    have := Nat.mul_le_mul_right S.card (by omega : n ≤ n+1)
    omega
  rw [siteCode,site_ticks e (mask_word S),MaskOp.steps,siteVisits]
  omega

def runSites (n : ℕ) (g : BitStore) (p : SiteOp) (inputs : List BitStore) :=
  (inputs.map (fun d => p.eval n g d)).toArray

def siteSteps (n : ℕ) (g : BitStore) (p : SiteOp) (inputs : List BitStore) :=
  (inputs.map (fun d => p.steps n g d+1)).sum

theorem stored_sites (e : ShowsGraph g E) (l : List (Finset (Fin n))) (b r : ℕ)
    (a : r ≤ b) (i : Fin l.length) (x y : Fin n) :
    ((runSites n g (siteCode b) (l.map maskWord))[i.val]?).map (fun z => z.bit r x y) =
      some (rankBall E (l.get i) r x y) := by
  rw [runSites,List.getElem?_toArray,List.getElem?_map,List.getElem?_map,
    List.getElem?_eq_getElem i.isLt,Option.map_some,Option.map_some,Option.map_some]
  exact congrArg some (site_value e _ _ _ a x y)

end SparseFO
