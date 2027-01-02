module
public import SparseFO.WindowRun

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {P X Z : Type} {K : Structures L} {n m : ℕ} {w : ℕ}

def WindowProof (D : StructureOn L Z) (f : RealFO L P Empty) (A B : ℝ) :=
  ∃ (v : ℕ) (run : (P → Finset Z) → Bool × ℕ), FromTables P Z v run ∧ (v:ℝ) ≤ A ∧
    ∀ (n : ℕ) (W : RowTests n) (p : Fin n → Bool) (m : ℕ → ℕ → P → Finset Z),
      (∀ i j, RealSat D f (m i j) Empty.elim ↔ rowWindow W p i j = true) →
      let t := windowRun (fun i j => run (m i j)) (probeHeight n) 0
      t.1 = (discoverRows W p).1 ∧ (t.2:ℝ) ≤ (discoverRows W p).2*B

theorem all_windows {D : StructureOn L Z} {f : RealFO L P Empty} {A B : ℝ}
    (u : CallsOn D f A B) : WindowProof D f A B := by
  obtain ⟨v,run,impl,a,h⟩ := u
  exact ⟨v,run,impl,a,fun _ _ _ _ t =>
    window_run _ _ (fun i j => ⟨(h _).1.trans (t i j),(h _).2⟩) _ _⟩

variable [Fintype (PositiveSymbols L)] [∀ n, Countable (L n)]
    [Encodable (Σ n, L n)] [Encodable (PositiveSymbols L)] [Finite (L 0)]
    (a : Fits L w) (b : ∀ n, L n → n ≤ 2) (fin : ∀ X D, K X D → Finite X)
    (low : HalfStable K)

include a b fin low in
theorem binary_windows (f : RealFO L P Empty) {ε : ℝ} (pos : 0 < ε) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ (Z X : Type) [Finite X] (_e : Z ≃ Option X) (D : StructureOn L Z), PiecesOf K Z D →
      WindowProof D f (A*(1+Nat.card X:ℝ)^(2+ε)) (B*(1+Nat.card X:ℝ)^(1+ε)) := by
  obtain ⟨k,_,h⟩ := stable_binary_extension (P := P) a b fin low
  obtain ⟨q,Q,g,fit,t⟩ := h f
  obtain ⟨A,B,u,v,r⟩ := t ε pos
  refine ⟨A,B,u,v,?_⟩
  intro Z X _ e D mem
  obtain ⟨i,dec,_,ok⟩ := r _ _ (push_piece e D mem)
  let _ := finite_host (WithEmpty (UniversalSchedule a) i).desc (prefixReduct (pushModel e D))
  exact all_windows (small_calls e dec.2.1 fit ok)

end
end SparseFO
