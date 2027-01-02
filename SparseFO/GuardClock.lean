module
public import SparseFO.GuardQuestion
public import SparseFO.GuardLoop

@[expose] public section
open Function Finset
namespace SparseFO


variable {P : Type} {m : ℕ} (Q : ℕ → GraphQuestion P 0) (f : P ≃ Fin m) (work : ℕ → ℕ)

abbrev GuardOrder (n : ℕ) (g : BitStore) :=
  ∀ i, SheetOrder n g (Q i)

def guardBit (n : ℕ) (g : BitStore) (b : MarkInput n P)
    (u : GuardOrder Q n g) (i : ℕ) :=
  let t := readyOutput n g f (Q i) (u i)
  answerAt (measuredAnswer (t.map relocate) (storeMarks f b)).2 (Fin.elim0 : Fin 0 → Fin n)

noncomputable def guardCharge (n : ℕ) (g : BitStore) (b : MarkInput n P)
    (u : GuardOrder Q n g) (i : ℕ) :=
  let p := Q i
  let t := readyOutput n g f p (u i)
  work i +
    prepareTicks f p n g (u i) + readTicks f t b

noncomputable def guardReply (n : ℕ) (g : BitStore) (b : MarkInput n P)
    (u : GuardOrder Q n g) (i : ℕ) :=
  (guardBit Q f n g b u i,guardCharge Q f work n g b u i)

def GuardEvidence (n : ℕ) (g : BitStore) (b : MarkInput n P)
    (u : GuardOrder Q n g) (i : ℕ) :=
  let p := Q i
  let t := readyOutput n g f p (u i)
  PreparedTrace f p n g (u i) t (prepareTicks f p n g (u i)) ∧
  ReadTrace f t b Fin.elim0 (guardBit Q f n g b u i) (readTicks f t b)

theorem guard_clock (i : ℕ) {K : ∀ X : Type, (X → X → Prop) → Prop}
    (nd : NowhereDense K) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (E : Fin n → Fin n → Prop), K _ E → Simple E →
      ∀ g, ShowsGraph g E → ∀ b (u : GuardOrder Q n g),
      GuardEvidence Q f n g b u i ∧
      (guardBit Q f n g b u i = true ↔ Sat (assignment E b) (Q i) Fin.elim0) ∧
      (i+2+(guardCharge Q f work n g b u i:ℝ)) ≤ C*((n:ℝ)+1)^(2+ε) := by
  let p := Q i
  let j := work i
  obtain ⟨C,c,t⟩ := graph_program f p (by decide) K nd ε pos
  refine ⟨(i:ℝ)+2+j+C+C,by positivity,?_⟩
  intro n E h s g e b u
  obtain ⟨pr,time,q⟩ := t n E h s g e (u i)
  obtain ⟨r,yes⟩ := (q b).2 Fin.elim0
  refine ⟨⟨pr,r⟩,yes,?_⟩
  have o : 1 ≤ (n:ℝ)+1 := by simp
  have le := (q b).1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    o (by linarith : (1:ℝ)+ε ≤ 2+ε)) c)
  have jt := le_mul_of_one_le_right (show 0 ≤ (i:ℝ)+2+j by positivity)
    (Real.one_le_rpow o (by positivity : 0 ≤ (2:ℝ)+ε))
  rw [add_mul,add_mul _ C]
  apply le_trans _ (add_le_add (add_le_add jt time) le)
  simp only [guardCharge,p,j,Nat.cast_add]
  exact le_of_eq (by ring)

end SparseFO
