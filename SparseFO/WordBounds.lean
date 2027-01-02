module
public import SparseFO.WordMachine
public import SparseFO.ZLoadCost

@[expose] public section
open Function Finset
namespace SparseFO
variable {m : ℕ} {d : BitFiles} {v : List ℕ}

def sweepBound (p : LoopBound) :=
  (p.plus (.fixed 1)).times ((LoopBound.fixed 8).times (p.plus (.fixed 1)))

theorem sweep_bound {x : ℕ} {a : LoopBound} (h : x ≤ a.atSize m) :
    doubleSweep x ≤ (sweepBound a).atSize m :=
  loops_times (loops_plus h (loops_fixed _ _)) (loops_times (loops_fixed 8 m)
    (loops_plus h (loops_fixed _ _)))

theorem op_ticks (x y : List Bool) (b : WordOp) :
    opTicks d x y b ≤ doubleSweep (inputCells d + x.length + y.length) := by
  have l (i : ℕ) : 4*(i+1) ≤ doubleSweep i := by
    unfold doubleSweep; nlinarith
  have t := l (inputCells d + x.length + y.length)
  have u : doubleSweep (x.length + y.length) ≤ doubleSweep (inputCells d + x.length + y.length) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
  cases b <;> rw [opTicks] <;> omega

def cycleBound (a b : LoopBound) :=
  let u := a.plus (.fixed 1)
  ((LoopBound.fixed 2).times u).plus (a.plus (a.times (((LoopBound.fixed 4).times u).plus
    (b.plus ((LoopBound.fixed 2).times (b.plus (.fixed 1)))))))

def Prog.bound (src : LoopBound) : Prog → LoopBound → LoopBound
  | .lit n,_ => .fixed (2*(n+1))
  | .size,_ => .mk 2 1
  | .arg i,s => (LoopBound.fixed 4).times ((s.plus (.fixed i)).plus (.fixed 1))
  | .op _ p q,s =>
    let a := p.bound src s
    let b := q.bound src s
    (((LoopBound.fixed 1).plus a).plus b).plus (sweepBound ((src.plus a).plus b))
  | .branch t p q,s => ((LoopBound.fixed 2).plus (t.bound src s)).plus
    ((p.bound src s).plus (q.bound src s))
  | .collect p q,s =>
    let a := p.bound src s
    cycleBound a (q.bound src (s.plus (a.plus (.fixed 1))))

theorem cycle_bound {a b : LoopBound} {p q : Prog}
    (hp : p.steps m d v ≤ a.atSize m)
    (hq : ∀ i ≤ a.atSize m, q.steps m d (i::v) ≤ b.atSize m) :
    (Prog.collect p q).steps m d v ≤ (cycleBound a b).atSize m := by
  have t := (word_length m d v p).trans hp
  let n := (p.eval m d v).length
  let u := a.plus (.fixed 1)
  let f := ((LoopBound.fixed 4).times u).plus
    (b.plus ((LoopBound.fixed 2).times (b.plus (.fixed 1))))
  have one (i : Fin n) :
      4*(i.val+1) + q.steps m d (i.val::v) + 2*((q.eval m d (i.val::v)).length+1) ≤ f.atSize m := by
    have l := i.isLt.le.trans t
    have z := hq _ l
    rw [add_assoc]
    exact loops_plus (loops_times (loops_fixed 4 m) (loops_plus l (loops_fixed _ _)))
      (loops_plus z (loops_times (loops_fixed _ _)
        (loops_plus ((word_length _ _ _ _).trans z) (loops_fixed _ _))))
  rw [Prog.steps]
  rw [add_assoc]
  exact loops_plus (loops_times (loops_fixed _ _) (loops_plus t (loops_fixed _ _)))
    (loops_plus hp ((list_ceiling _ _ _ one).trans
      (loops_times (by rw [List.length_finRange]; exact t) le_rfl)))

theorem prog_bound {a s : LoopBound} (hd : inputCells d ≤ a.atSize m)
    (hv : stackCells v ≤ s.atSize m) (p : Prog) :
    p.steps m d v ≤ (p.bound a s).atSize m := by
  induction p generalizing v s with
  | lit => exact loops_fixed _ _
  | size => simp [Prog.bound,Prog.steps,LoopBound.atSize]
  | arg i => exact loops_times (loops_fixed 4 m) (loops_plus (loops_plus hv
      (loops_fixed i m)) (loops_fixed 1 m))
  | op b p q x y =>
    have h := x hv
    have g := y hv
    exact loops_plus (loops_plus (loops_plus (loops_fixed 1 m) h) g)
      ((op_ticks _ _ _).trans (sweep_bound (loops_plus
        (loops_plus hd ((word_length _ _ _ _).trans h)) ((word_length _ _ _ _).trans g))))
  | branch t p q a x y =>
    rw [Prog.bound,Prog.steps]
    apply loops_plus (loops_plus (loops_fixed 2 m) (a hv))
    split
    · exact (Nat.le_add_right _ _).trans (loops_plus (x hv) (y hv))
    exact (Nat.le_add_left _ _).trans (loops_plus (x hv) (y hv))
  | collect p q x y =>
    rw [Prog.bound]
    apply cycle_bound (x hv)
    intro i hi
    apply y
    rw [stack_push]
    exact loops_plus hv (loops_plus hi (loops_fixed _ _))

theorem closed_bound {a : LoopBound} (hd : inputCells d ≤ a.atSize m) (p : Prog) :
    p.steps m d [] ≤ (p.bound a (.fixed 1)).atSize m :=
  prog_bound (v := []) (s := .fixed 1) hd (loops_fixed 1 m) p

end SparseFO
