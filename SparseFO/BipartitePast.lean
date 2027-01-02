module
public import SparseFO.BipartiteLimit

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO
variable {H G : Type}
abbrev LeftAxis (H : Type) := ℕ ⊕ₗ H
abbrev Initial (i : ℕ) : LeftAxis H := toLex (.inl i)
abbrev TailIndex (x : H) : LeftAxis H := toLex (.inr x)
abbrev BipPlace (H G : Type) := BipPlacement (LeftAxis H) G
abbrev BipFamily (W : Pattern → Type) (w : BipPlace H G) := W w.stage
abbrev RowHistory (n : ℕ) (w : BipPlace H G) : Fin n → Fin w.stage.l :=
  fun i => w.row (Initial i.val)
abbrev RowHistoryMap (W : Pattern → Type) (n : ℕ) :=
  ∀ s : Pattern, (Fin n → Fin s.l) → W s
abbrev BipUniverse (W : Pattern → Type) (U : Ultrafilter (BipPlace H G)) := Ultra U (BipFamily W)

variable {L : ℕ → Type} {W : Pattern → Type} {U : Ultrafilter (BipPlace H G)}
  {D : ∀ s, StructureOn L (W s)} {I J : Type}

def BipPast (W : Pattern → Type) (U : Ultrafilter (BipPlace H G)) : Set (BipUniverse W U) :=
  {x | ∃ n, ∃ f : RowHistoryMap W n, LiftPoint U (X := BipFamily W)
    (fun w => f w.stage (RowHistory n w)) = x}

noncomputable abbrev BipModel (D : ∀ s, StructureOn L (W s)) (U : Ultrafilter (BipPlace H G)) :=
  LimitModel (W := BipFamily W) (fun w => D w.stage) U

theorem bip_past_tuple [Finite I] {a : I → BipUniverse W U} (h : InBase (BipPast W U) a) :
    ∃ n, ∃ f : ∀ s : Pattern, (Fin n → Fin s.l) → I → W s,
      EmbedTuple U (W := BipFamily W) (fun w => f w.stage (RowHistory n w)) = a := by
  let _ := Fintype.ofFinite I
  change ∀ i, ∃ n, ∃ f : RowHistoryMap W n, LiftPoint U (X := BipFamily W)
    (fun w => f w.stage (RowHistory n w)) = a i at h
  choose n f hf using h
  let m := univ.sup n
  have le (i) : n i ≤ m := le_sup (f := n) (mem_univ i)
  exact ⟨m,fun s v i => f i s (v ∘ Fin.castLE (le i)),funext hf⟩

variable [∀ s, Nonempty (W s)]

theorem bip_past_formula {R : (I → BipUniverse W U) → Prop}
    (h : Over (BipModel D U) (BipPast W U) R) :
    ∃ n, ∃ F : ∀ s : Pattern, (Fin n → Fin s.l) → (I → W s) → Prop,
      ∀ a : ∀ w : (BipPlace H G), I → W w.stage, R (EmbedTuple U (W := BipFamily W) a) ↔
        Mean U (fun w => F w.stage (RowHistory n w) (a w)) := by
  obtain ⟨P,_,f,m,hm,e⟩ := h
  let A := Σ p : P, ↥(m p)
  let a : A → BipUniverse W U := fun i => i.2.val
  obtain ⟨n,b,hb⟩ := bip_past_tuple (a := a) (fun i => hm _ i.2.property)
  let r := fun (s : Pattern) (v : Fin n → Fin s.l) (p : P) =>
    univ.image fun i : ↥(m p) => b s v ⟨p,i⟩
  have marks (p : P) (x : ∀ w, BipFamily W w) :
      LiftPoint U x ∈ m p ↔ Mean U (fun w => x w ∈ r w.stage (RowHistory n w) p) := by
    let q := fun (i : ↥(m p)) (w : (BipPlace H G)) => b w.stage (RowHistory n w) ⟨p,i⟩ = x w
    have eq (i : ↥(m p)) : Mean U (q i) ↔ i.val = LiftPoint U x := by
      have t : LiftPoint U (X := BipFamily W) (fun w => b w.stage (RowHistory n w) ⟨p,i⟩) =
          i.val := congrFun hb ⟨p,i⟩
      exact (lift_equal U _ _).symm.trans (by rw [t])
    have t (w : (BipPlace H G)) : x w ∈ r w.stage (RowHistory n w) p ↔ ∃ i, q i w := by simp [r,q]
    rw [mean_congr U t,← finite_mean_exists U q]
    simp [eq]
  refine ⟨n,fun s v => RealSat (D s) f (r s v),fun z => (e _).symm.trans ?_⟩
  let _ : ∀ w : (BipPlace H G), Nonempty (BipFamily W w) := fun _ => inferInstanceAs (Nonempty (W _))
  exact limit_truth (D := fun w : (BipPlace H G) => D w.stage) U f m
    (fun w => r w.stage (RowHistory n w)) marks z

theorem bip_past_elementary (D : ∀ s, StructureOn L (W s)) (U : Ultrafilter (BipPlace H G)) :
    ElementaryBase (BipModel D U) (BipPast W U) := by
  rintro I _ R hr ⟨a,g⟩
  obtain ⟨n,F,e⟩ := bip_past_formula hr
  rw [← factors_embed U a,e] at g
  have choose_one (s) (v) : ∃ b, (∃ c, F s v c) → F s v b := by
    by_cases h : ∃ c, F s v c
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨fun _ => Classical.ofNonempty,fun t => (h t).elim⟩
  choose b hb using choose_one
  exact ⟨_,fun i => ⟨n,fun s v => b s v i,rfl⟩,
    (e (fun w => b w.stage (RowHistory n w))).mpr (Eventually.mono g fun w p => hb _ _ ⟨_,p⟩)⟩


end SparseFO
