module
public import SparseFO.BipartitePast

@[expose] public section
open Function Filter
open scoped Classical
namespace SparseFO
variable {L : ℕ → Type} {H G X : Type} [LinearOrder H] [LinearOrder G]
  {W : Pattern → Type} {r : LeftAxis H → G → Prop} {U : Ultrafilter (BipPlace H G)}
  {n m k : ℕ}

def AfterPrefix (n : ℕ) (a : Fin m → LeftAxis H) :=
  ∀ (i : Fin n) j, Initial i.val < a j

def Prefixed (n : ℕ) (a : Fin m → LeftAxis H) : Fin n ⊕ₗ Fin m → LeftAxis H :=
  fun i => Sum.elim (fun t : Fin n => Initial t.val) a (ofLex i)

theorem prefixed_mono {a : Fin m → LeftAxis H} (h : StrictMono a) (e : AfterPrefix n a) :
    StrictMono (Prefixed n a) := by
  intro i j lt
  rw [Sum.Lex.lt_def] at lt
  unfold Prefixed
  generalize ofLex i = u, ofLex j = v at *
  rcases u with u|u <;> rcases v with v|v
  · exact Sum.Lex.inl_lt_inl_iff.mpr (show u < v from Sum.Lex.inl_lt_inl_iff.mp lt)
  · exact e u v
  · exact (Sum.Lex.not_inr_lt_inl lt).elim
  exact h (Sum.Lex.inr_lt_inr_iff.mp lt)

theorem prefix_shift (law : BipLaw r U) (zero : ∀ i j, ¬ r (Initial i) j)
    (a b : Fin m → LeftAxis H) (c d : Fin k → G)
    (ma : StrictMono a) (mb : StrictMono b) (mc : StrictMono c) (md : StrictMono d)
    (ha : AfterPrefix n a) (hb : AfterPrefix n b)
    (bits : ∀ i j, r (a i) (c j) ↔ r (b i) (d j))
    (F : ∀ s : Pattern, (Fin n → Fin s.l) → (Fin m → Fin s.l) → (Fin k → Fin s.r) → Prop) :
    Mean U (fun w => F w.stage (RowHistory n w) (w.row ∘ a) (w.col ∘ c)) ↔
    Mean U (fun w => F w.stage (RowHistory n w) (w.row ∘ b) (w.col ∘ d)) := by
  let e := Fintype.orderIsoFinOfCardEq (Fin n ⊕ₗ Fin m) rfl
  have eq (z : Fin n ⊕ₗ Fin m) (j) :
      r (Prefixed n a z) (c j) ↔ r (Prefixed n b z) (d j) := by
    unfold Prefixed
    cases ofLex z with
    | inl i => exact iff_of_false (zero _ _) (zero _ _)
    | inr i => exact bits i j
  have g := law.same (Prefixed n a ∘ e) (Prefixed n b ∘ e) c d
    ((prefixed_mono ma ha).comp e.strictMono) ((prefixed_mono mb hb).comp e.strictMono)
    mc md (fun i => eq (e i))
    (fun s u => F s (fun i => u (e.symm (toLex (.inl i)))) (fun i => u (e.symm (toLex (.inr i)))))
  simp only [comp_apply,OrderIso.apply_symm_apply] at g
  exact g

def TailInvariant (D : StructureOn L X) (M : Set X) (r : LeftAxis H → G → Prop)
    (x : LeftAxis H → X) (y : G → X) :=
  ∀ (m k : ℕ) (R : (Fin m → X) → (Fin k → X) → Prop), BinaryOver D M R →
  ∃ n, ∀ (a b : Fin m → LeftAxis H) (c d : Fin k → G),
    StrictMono a → StrictMono b → StrictMono c → StrictMono d →
    AfterPrefix n a → AfterPrefix n b →
    (∀ i j, r (a i) (c j) ↔ r (b i) (d j)) →
    (R (x ∘ a) (y ∘ c) ↔ R (x ∘ b) (y ∘ d))

abbrev RowPoint (U : Ultrafilter (BipPlace H G)) (x : ∀ s : Pattern, Fin s.l → W s)
    (i : LeftAxis H) := LiftPoint U (X := BipFamily W) (fun w => x w.stage (w.row i))
abbrev ColPoint (U : Ultrafilter (BipPlace H G)) (y : ∀ s : Pattern, Fin s.r → W s)
    (j : G) := LiftPoint U (X := BipFamily W) (fun w => y w.stage (w.col j))

theorem bip_invariant [∀ s, Nonempty (W s)] (D : ∀ s, StructureOn L (W s))
    (law : BipLaw r U) (zero : ∀ i j, ¬ r (Initial i) j)
    (x : ∀ s : Pattern, Fin s.l → W s) (y : ∀ s : Pattern, Fin s.r → W s) :
    TailInvariant (BipModel D U) (BipPast W U) r (RowPoint U x) (ColPoint U y) := by
  intro m k R h
  obtain ⟨n,F,t⟩ := bip_past_formula h
  refine ⟨n,fun a b c d ma mb mc md ha hb e => ?_⟩
  let Z := fun (a : Fin m → LeftAxis H) (c : Fin k → G) (w : BipPlace H G) =>
    Sum.elim (x w.stage ∘ w.row ∘ a) (y w.stage ∘ w.col ∘ c)
  exact (t (Z a c)).trans ((prefix_shift law zero a b c d ma mb mc md ha hb e
    (fun s v u z => F s v (Sum.elim (x s ∘ u) (y s ∘ z)))).trans (t (Z b d)).symm)

end SparseFO
