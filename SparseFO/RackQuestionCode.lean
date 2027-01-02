module
public import SparseFO.RackAllRates

@[expose] public section
open Function Finset
namespace SparseFO

open Encodable
variable {L : ℕ → Type} [ShelfKeys L] {P V Q W : Type} [Encodable Q]

def packTest : {P V W : Type} → [Encodable W] → {p : RealFO L P V} →
    Wiring p → (P → Q) → (V → W) → FormulaCode
  | _,_,_,_,_,@Wiring.eq _ _ _ i j,_,f => .eq (encode (f i)) (encode (f j))
  | _,_,_,_,_,@Wiring.atom _ _ _ k r v,_,f => .rel (encode (⟨k,r⟩ : Σ n, L n)) [encode (f ∘ v)]
  | _,_,_,_,_,@Wiring.mark _ _ _ i j,g,f => .bind 0 [encode (g i,f j)] (.eq 0 0)
  | _,_,_,_,_,.neg d,g,f => .neg (packTest d g f)
  | _,_,_,_,_,.conj d e,g,f => .both (packTest d g f) (packTest e g f)
  | _,_,_,_,_,@Wiring.allOf _ _ _ J _ _ _ d,g,f =>
    NumberAll (fun j => packTest (d j) g f) (dictionary J)
  | _,_,_,_,_,@Wiring.ex _ _ _ J _ _ _ d,g,f =>
    .bind (Fintype.card J + 1) [] (packTest d g (Sum.map fintypeEquivFin f))
  | _,_,_,_,_,@Wiring.subst _ _ _ _ _ a b _ d,g,f => packTest d (g ∘ a) (f ∘ b)

theorem pack_test [Encodable W] {p : RealFO L P V} (w : Wiring p) (g : P → Q) (f : V → W)
    {X : Type} (D : StructureOn L X) (M : Q → Finset X) (a : W → X) :
    RealSat D (DecodeTest L Q W (packTest w g f)) M a ↔ RealSat D p (M ∘ g) (a ∘ f) := by
  induction w generalizing W with
  | eq => simp [packTest,DecodeTest,encodek,RealSat]
  | atom =>
    simp only [packTest,DecodeTest,DecodeRel,List.headD_cons,encodek,RealSat,comp_assoc]
  | mark => simp [packTest,DecodeTest,encodek,RealSat]
  | neg _ ih => rw [packTest,DecodeTest]; exact not_congr (ih g f a)
  | conj _ _ ih jh => rw [packTest,DecodeTest]; exact and_congr (ih g f a) (jh g f a)
  | allOf _ ih =>
    rw [packTest,number_all,RealSat]
    exact ⟨fun h j => (ih j g f a).mp (h j (dictionary_full _)),fun h j _ => (ih j g f a).mpr (h j)⟩
  | @subst _ _ _ _ b c _ _ ih => exact ih (g ∘ b) (f ∘ c) a
  | @ex _ _ J _ _ _ _ ih =>
    let e : J ≃ Fin (Fintype.card J) := fintypeEquivFin
    have b (v : Fin (Fintype.card J) → X) : Sum.elim v a ∘ Sum.map e f =
        Sum.elim (v ∘ e) (a ∘ f) := by funext i; cases i <;> rfl
    rw [packTest,DecodeTest,RealSat,RealSat]
    constructor
    · rintro ⟨v,z⟩
      have t := (ih g (Sum.map e f) (Sum.elim v a)).mp z
      rw [b] at t
      exact ⟨_,t⟩
    rintro ⟨v,t⟩
    refine ⟨v ∘ e.symm,(ih g (Sum.map e f) _).mpr ?_⟩
    rwa [b,show (v ∘ e.symm) ∘ e = v by funext i; simp]

end SparseFO
