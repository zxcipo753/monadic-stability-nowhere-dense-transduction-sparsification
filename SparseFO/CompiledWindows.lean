module
public import SparseFO.IntervalEngine
public import SparseFO.ArrayAnswers

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m k : ℕ} {P I A : Type} [Fintype I] [Fintype A] [Encodable I] [Encodable A]

variable {E : Fin n → Fin n → Prop} {g : BitStore}

theorem window_ticks (f : P ≃ Fin k) (c : P → Fin n → EndpointBit)
    (t : ObjectTape n) (l u : ℕ) :
    let code : WindowCode n := ⟨printCopies f c,t.map relocate⟩
    8+code.steps l u ≤ 10*consultTape k t := by
  have x := paint_steps f c l u
  have a : 0 < tapeWidth k t := by unfold tapeWidth BinaryLength; omega
  have z := Nat.le_mul_of_pos_right
    (16*(tapeQuery (t.map relocate)+2)+(k+1)*(n+1)) a
  dsimp only [WindowCode.steps,consultTape]
  rw [mul_add k,mul_one,← mul_assoc,mul_comm k 9,mul_assoc] at x
  rw [add_mul k 1 (n+1),one_mul,mul_add k,mul_one] at z ⊢
  omega

theorem compiled_windows (f : P ≃ Fin k) (q : GraphQuestion P 0) (s : Simple E)
    (e : ShowsGraph g E) {marks : (WindowLabels I A → Finset (Fin m)) → MarkInput n P}
    (h : JustCopies marks) :
    let t := graphTape f q s g
    ∃ code : WindowCode n, code.check = t.map relocate ∧
      ∀ (p : BitStore) (a : A → Finset (Fin m)), SourceMarks p a →
      ∀ (d : ℕ) (W : RowTests d) (b : Fin d → Bool),
        (∀ l u, Sat (assignment E (marks (windowMarks l u a))) q Fin.elim0 ↔
          rowWindow W b l u = true) →
        let job := descentCode (probeHeight d)
        job.eval code p 0 [] = (discoverRows W b).1 ∧
        job.steps code p 0 ≤ (discoverRows W b).2*(10*consultTape k t) := by
  intro t
  obtain ⟨c,r⟩ := copies_program f h
  let code : WindowCode n := ⟨printCopies f c,t.map relocate⟩
  refine ⟨code,rfl,?_⟩
  intro p a u d W b sat job
  have eq : code.eval p = rowWindow W b := by
    funext l z
    apply Bool.eq_iff_iff.mpr
    refine Iff.trans ?_ (sat l z)
    dsimp only [code,WindowCode.eval,t]
    rw [r p a u,graph_tape f q s e]
    exact marked_tape f q (by decide) s _ Fin.elim0
  have x := descent_eval code p (probeHeight d) 0 []
  have y := descent_steps code p (probeHeight d) 0 _ (window_ticks f c t)
  rw [List.append_nil,eq] at x
  rw [eq] at y
  exact ⟨x,y⟩

end SparseFO
