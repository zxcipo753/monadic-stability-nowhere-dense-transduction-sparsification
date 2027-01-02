module
public import SparseFO.ZInputStream
public import SparseFO.ZRadix

@[expose] public section
open Function Finset
namespace SparseFO

variable {d m w : ℕ} {L : ℕ → Type}

theorem list_ceiling {α : Type} (s : List α) (f : α → ℕ) (b : ℕ)
    (h : ∀ x, f x ≤ b) : (s.map f).sum ≤ s.length*b := by
  apply ((s.map f).sum_le_length_nsmul b ?_).trans
  · simp
  intro x t
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp t
  exact h y

/-- Each dense digit uses a quotient and a remainder; allow a third
split for the outer tag. Store powers by repeated unary multiplication. -/
def digitPrice (b : ℕ) := 3*splitPrice b + 12*(b+1)*(b+1)

def digitPriceBound (P : LoopBound) :=
  let q := P.plus (.fixed 1)
  ((LoopBound.fixed 3).times (splitBudget P)).plus (((LoopBound.fixed 12).times q).times q)

theorem digit_price {b : ℕ} {P : LoopBound} (e : b ≤ P.atSize m) :
    digitPrice b ≤ (digitPriceBound P).atSize m :=
  let u := loops_plus e (loops_fixed 1 m)
  loops_plus (loops_times (loops_fixed _ _) (split_budget e))
    (loops_times (loops_times (loops_fixed _ _) u) u)

def sourceCharge : RawRelation m d → ℕ
  | .dense _ => (m^d+1)*((d+1)*digitPrice (m^d+m))
  | .listed l => (l.map fun v => (∑ i, (unpackField (v i)).2)+1).sum

def sourcePlan (d : ℕ) :=
  let q := LoopBound.mk 1 d
  let b := digitPriceBound (q.plus linearSlot)
  let f := ((LoopBound.fixed d).times ⟨17,1⟩).plus (.fixed 1)
  ((q.plus (.fixed 1)).times ((LoopBound.fixed (d+1)).times b)).plus (q.times f)

theorem source_charge (a : RelationData m d) :
    sourceCharge (rawRelation a) ≤ (sourcePlan d).atSize m := by
  have p : m^d ≤ (LoopBound.mk 1 d).atSize m := by
    simp only [LoopBound.atSize,one_mul]; exact Nat.pow_le_pow_left (by omega) _
  cases a with
  | dense f =>
    exact (Nat.le_add_right _ _).trans (loops_plus (loops_times (loops_plus p (loops_fixed _ _))
      (loops_times (loops_fixed _ _) (digit_price (loops_plus p ((Nat.le_succ _).trans (linear_slot m))))))
      (Nat.zero_le _))
  | listed l h =>
    have t := h.length_le_card
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at t
    have bound (v : Fin d → Fin m) : (∑ i, (unpackField (shortField (v i))).2)+1 ≤
        (((LoopBound.fixed d).times ⟨17,1⟩).plus (.fixed 1)).atSize m := by
      apply loops_plus _ (loops_fixed _ _)
      refine loop_sum _ (by rw [Fintype.card_fin]; exact loops_fixed d m) fun i => ?_
      apply (unpack_field _).2.trans
      simp only [LoopBound.atSize,pow_one]; have := (v i).isLt; omega
    simp only [rawRelation,sourceCharge,List.map_map,comp_def]
    apply (list_ceiling _ _ _ bound).trans
    exact (Nat.le_add_left _ _).trans (loops_plus (Nat.zero_le _) (loops_times (t.trans p) le_rfl))

variable [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] (c : SymbolIndex L)

def loadCharge (x : Fin m) (D : WireFamily L m) :=
  (unpackField (shortField m)).2 + (∑ s, sourceCharge (D s)) + 4*tapeSpace (loadInput c x D)

def loadPlan (w : ℕ) :=
  let b := LoopBound.join (fun s : SymbolSet L => sourcePlan s.1)
  ((LoopBound.mk 17 1).plus ((LoopBound.fixed (Fintype.card (SymbolSet L))).times b)).plus
    ((LoopBound.fixed 4).times (recordsBound c w))

theorem load_charge (a : Fits L w) (x : Fin m) (D : InputFamily L m) :
    loadCharge c x (sendInput D) ≤ (loadPlan c w).atSize m := by
  rw [loadCharge,load_input]
  have u : (unpackField (shortField m)).2 ≤ (LoopBound.mk 17 1).atSize m := by
    apply (unpack_field _).2.trans; simp only [LoopBound.atSize,pow_one]; omega
  exact loops_plus (loops_plus u (loop_sum _ (loops_fixed _ _) fun s =>
    loops_join (fun s : SymbolSet L => sourcePlan s.1) s (source_charge (D s))))
    (loops_times (loops_fixed _ _) (records_bound c a _))

end SparseFO
