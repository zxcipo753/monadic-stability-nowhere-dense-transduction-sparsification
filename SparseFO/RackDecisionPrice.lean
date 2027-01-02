module
public import SparseFO.RackProgramRate

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {K : Structures L} {T : Type} [Fintype T] [Encodable T]
    {k m : ℕ} (a : Fits L (k+1)) {p : Bare L Empty} (w : Wiring p) (h : WiredBounds L) (d : ℕ)

def readPrice (R : GraphReader L T) (b : ℕ → ℕ) :=
  let C := shelfQuote b d (decisionFeed w R) (Fintype.card (T ⊕ Empty))+1
  C+C

variable [PagePlan]

omit [ShelfKeys L] in
theorem read_price (R : GraphReader L T) (b : ℕ → ℕ) (H : Rack T m) (D : InputFamily L m)
    (ok : CorrectGraph H.graph R (inputFamily D) H.point)
    (mem : BudgetGraph b (H.graph.binary ())) (s : Simple (H.graph.binary ())) :
    ((decideOnRack w R H).2:ℝ) ≤ readPrice w d R b*((H.size:ℝ)+1)^(2+tolerance d) := by
  obtain ⟨_,x,t⟩ := mount_quote b d (decisionFeed w R) (testNumbers T) (fun _ => p)
    _ _ _ (Equiv.refl _) (inputFamily D) H.graph H.point ok.1 (fun _ => decision_feed w R ok) mem s
  have y := (t () Empty.elim).2
  dsimp only [decideOnRack]
  rw [Nat.cast_add]
  conv => rhs; rw [readPrice,Nat.cast_add,Nat.cast_add_one,add_mul]
  exact add_le_add x (y.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)) (by positivity)))

def decisionPrice :=
  let l := nextPrecision 2 d
  rateSub 2 (vertexRate a h l)
    (∑ i ∈ Icc 0 (cutNumber a h+1), readPrice w l (rackReader a i) (banNumber a h))

theorem decision_price (D : InputFamily L m) (mem : Nonempty (Fin m) → NumericalTheory h _ (inputFamily D))
    (r : RackOutput a m) (st : Represents a D r) :
    ((rackAnswer a w r).2:ℝ) ≤ decisionPrice a w h d * ((m:ℝ)+2)^(2+tolerance d) := by
  let l := nextPrecision 2 d
  let cost := fun i => readPrice w l (rackReader a i) (banNumber a h)
  let B := ∑ i ∈ Icc 0 (cutNumber a h+1), cost i
  have le : cost r.1 ≤ B := single_le_sum (f := cost) (fun _ _ => Nat.zero_le _)
    (mem_Icc.mpr ⟨Nat.zero_le _,selected_number a h mem st.1⟩)
  have g : BudgetGraph (banNumber a h) (r.2.graph.binary ()) :=
    fun i => ban_number a h i mem st
  have s := (rack_graph (K := fun X D => Nonempty X → NumericalTheory h X D) mem st).2
  have t := read_price w l (rackReader a r.1) (banNumber a h) _ D (rack_read st) g s
  have v := (show (r.2.size:ℝ)+1 ≤ r.2.size+3 by linarith).trans (stamp_rate a h l mem st)
  have z := rate_sub (k := 2) (D := B) (y := ((rackAnswer a w r).2:ℝ)) d (by omega)
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity) v
    (by rw [Nat.cast_ofNat]; exact t.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (by positivity)))
  rw [Nat.cast_ofNat] at z
  exact z

def evaluationPrice := programRate k L a h d + decisionPrice a w h d

theorem program_time (fin : ∀ X D, K X D → Finite X) (ok : Controls K h)
    (D : InputFamily L m) (mem : K _ (inputFamily D)) {r t} (run : rackProgram k L a m D r t) :
    (t:ℝ) ≤ programRate k L a h d * ((m:ℝ)+2)^((k:ℝ)+3+tolerance d) := by
  obtain ⟨_,_,f,_,b⟩ := program_rate k L a K h d fin ok m D (own_piece mem)
  obtain ⟨rfl,rfl⟩ := rack_unique k L a _ _ _ _ _ _ run f
  exact b

theorem evaluation_price (fin : ∀ X D, K X D → Finite X) (ok : Controls K h)
    (D : InputFamily L m) (mem : K _ (inputFamily D)) {x t} (run : EvaluationRun a w D x t) :
    (t:ℝ) ≤ evaluationPrice a w h d * ((m:ℝ)+2)^((k:ℝ)+3+tolerance d) := by
  obtain ⟨r,l,g,rfl,rfl⟩ := run
  have v := decision_price a w h d D (numerical_memory _ ok mem) r (rack_sound a g)
  rw [Nat.cast_add,evaluationPrice,Nat.cast_add,add_mul]
  apply add_le_add (program_time a h d fin ok D mem g)
  exact v.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith [Nat.cast_nonneg (α := ℝ) k])) (by positivity))

end SparseFO
