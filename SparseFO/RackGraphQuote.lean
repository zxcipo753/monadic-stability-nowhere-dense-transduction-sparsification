module
public import SparseFO.RackPressPrice

@[expose] public section
open Function Finset
namespace SparseFO

variable (b : ℕ → ℕ) (d : ℕ) {P : Type} {n k m : ℕ} {E : Fin n → Fin n → Prop} {g : BitStore}

def tapeQuote (m : ℕ) (p : GraphQuestion P k) (d : ℕ) :=
  widePrice d (1536*panelPrice b p (finer 1 d)+(m+1))

theorem tape_quote (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1)
    (s : Simple E) (mem : BudgetGraph b E) (e : ShowsGraph g E) (c : CodeOrders n g p) :
    let t := objectCode n g f p c
    (installTape m t:ℝ) ≤ tapeQuote b m p d*((n:ℝ)+1)^(2+tolerance d) ∧
    (consultTape m t:ℝ) ≤ tapeQuote b m p d*((n:ℝ)+1)^(1+tolerance d) := by
  intro t
  let j := finer 1 d
  let B := 1536*panelPrice b p j+(m+1)
  have u := panel_price b j s mem p small
  rw [← (indexed_panel e s p c).1] at u
  obtain ⟨r,y⟩ := tape_prices (indexedPanel n g p c) m (fun i => (f i).val)
    (by positivity) (tolerance_range j).1 u
  have z : (B:ℝ) = 1536*(panelPrice b p j:ℝ)+((m:ℝ)+1) := by unfold B; push_cast; rfl
  rw [← z] at r y
  have w : (tapeWidth m t:ℝ) ≤ widthPrice j B*((n:ℝ)+1)^tolerance j := width_price _ _ _ _ r
  constructor
  · have l : 16*(tapeSetup t+2)+(m+1)*(n+1) ≤ tapeCells m t := by unfold tapeCells; omega
    exact (Nat.cast_le.mpr (Nat.mul_le_mul_right (tapeWidth m t) l)).trans (wide_price _ _ _ _ r)
  rw [consultTape,Nat.cast_mul]
  apply (mul_le_mul y w (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity),show tolerance j = _ from half_rate d,
    show (1:ℝ)+tolerance d/2+tolerance d/2 = 1+tolerance d by ring,tapeQuote,widePrice,Nat.cast_mul]

def graphQuote (m : ℕ) (p : GraphQuestion P k) (d : ℕ) :=
  pressPrice b p d + tapeQuote b m p d

theorem graph_quote (f : P ≃ Fin m) (p : GraphQuestion P k) (small : k ≤ 1)
    (s : Simple E) (mem : BudgetGraph b E) (e : ShowsGraph g E) (a : SheetOrder n g p) :
    (prepareTicks f p n g a:ℝ) ≤ graphQuote b m p d*((n:ℝ)+1)^(2+tolerance d) ∧
    ∀ u, (readTicks f (readyOutput n g f p a) u:ℝ) ≤
      graphQuote b m p d*((n:ℝ)+1)^(1+tolerance d) := by
  obtain ⟨c,q,_⟩ := press_cells e f p a
  have t : readyOutput n g f p a = writeObject n g f p c :=
    congrArg (fun w => stackAssembly w (fun i => (f i).val)) q
  obtain ⟨x,y⟩ := tape_quote b d f p small s mem e c
  rw [prepareTicks,t,write_object,graphQuote,Nat.cast_add,Nat.cast_add,add_mul]
  refine ⟨add_le_add (press_price b d f p small s mem e a) x,?_⟩
  intro u
  exact (Nat.cast_le.mpr (answer_width _ (storeMarks f u) m)).trans
    (y.trans (mul_le_mul_of_nonneg_right (by simp) (by positivity)))

end SparseFO
