module
public import SparseFO.Serialize
public import Mathlib.Logic.Encodable.Pi

@[expose] public section
open Function Encodable
namespace SparseFO

/-- Retain executable dictionaries precisely at the two places where
the underlying formula type remembers only finiteness. -/
inductive Wiring {L : ℕ → Type} : {P V : Type} → RealFO L P V → Type 1 where
  | eq {P V} {i j : V} : Wiring (RealFO.eq (L := L) (P := P) i j)
  | atom {P V k} {r : L k} {g : Fin k → V} : Wiring (RealFO.atom (P := P) r g)
  | mark {P V} {i : P} {j : V} : Wiring (RealFO.mark (L := L) i j)
  | neg {P V} {p : RealFO L P V} : Wiring p → Wiring (.neg p)
  | conj {P V} {p q : RealFO L P V} : Wiring p → Wiring q → Wiring (.conj p q)
  | allOf {P V J : Type} [Fintype J] [Encodable J] {p : J → RealFO L P V} :
      (∀ j, Wiring (p j)) → Wiring (.allOf p)
  | ex {P V J : Type} [Fintype J] [Encodable J] {p : RealFO L P (J ⊕ V)} :
      Wiring p → Wiring (.ex p)
  | subst {P V Q W} {g : P → Q} {h : V → W} {p : RealFO L P V} :
      Wiring p → Wiring (.subst g h p)

variable {L : ℕ → Type} {V P X J : Type}

def NumberBlock [Fintype J] [Encodable J] (f : V → ℕ) : J ⊕ V → ℕ :=
  Sum.elim (fun j => (fintypeEquivFin j).val) (fun i => Fintype.card J + f i)

def WiredCode (c : SymbolIndex L) : {P V : Type} → {p : RealFO L P V} →
    Wiring p → (P → List ℕ) → (V → ℕ) → FormulaCode
  | _,_,_,@Wiring.eq _ _ _ i j,_,f => .eq (f i) (f j)
  | _,_,_,@Wiring.atom _ _ _ _ r v,_,f => .rel (c ⟨_,r⟩) (List.ofFn (f ∘ v))
  | _,_,_,@Wiring.mark _ _ _ i j,m,f => .neg (CodeAll (fun k => .neg (.eq (f j) k)) (m i))
  | _,_,_,.neg d,m,f => .neg (WiredCode c d m f)
  | _,_,_,.conj d e,m,f => .both (WiredCode c d m f) (WiredCode c e m f)
  | _,_,_,@Wiring.allOf _ _ _ J _ _ _ d,m,f =>
    CodeAll (fun j => WiredCode c (d j) m f)
      ((List.finRange (Fintype.card J)).map fintypeEquivFin.symm)
  | _,_,_,@Wiring.ex _ _ _ J _ _ _ d,m,f =>
    QuantifyBlock (Fintype.card J)
      (WiredCode c d (fun i => (m i).map (Fintype.card J + ·)) (NumberBlock f))
  | _,_,_,@Wiring.subst _ _ _ _ _ g h _ d,m,f => WiredCode c d (m ∘ g) (f ∘ h)

theorem wired_truth (c : SymbolIndex L) (H : CountModel X) {p : RealFO L P V}
    (d : Wiring p) (m : P → List ℕ) (f : V → ℕ) (v : List X) (a : P → Finset X)
    (h : ListedMarks H.point v m a) :
    CodeSat H (WiredCode c d m f) v ↔ RealSat (DecodedModel c H) p a (Lookup H.point v ∘ f) := by
  induction d generalizing v with
  | eq => exact Iff.rfl
  | atom => rw [WiredCode,CodeSat,args_of_fn]; exact Iff.rfl
  | mark =>
    rw [WiredCode,CodeSat,code_all,RealSat,h]
    simp only [CodeSat,comp_apply,not_forall,not_not,exists_prop]
  | neg _ ih => exact not_congr (ih _ _ v _ h)
  | conj _ _ ih jh => exact and_congr (ih _ _ _ _ h) (jh _ _ _ _ h)
  | @subst _ _ _ _ g _ _ _ ih => exact ih _ _ v _ (fun i => h (g i))
  | @allOf P V J _ _ p d ih =>
    rw [WiredCode,code_all,RealSat]
    refine ⟨fun e j => (ih j m f v a h).mp (e j ?_),
      fun e j _ => (ih j m f v a h).mpr (e j)⟩
    exact List.mem_map.mpr ⟨fintypeEquivFin j,List.mem_finRange _,fintypeEquivFin.symm_apply_apply j⟩
  | @ex P V J _ _ p d ih =>
    rw [WiredCode,quantify_block,RealSat]
    let e : J ≃ Fin (Fintype.card J) := fintypeEquivFin
    have step (u : Fin (Fintype.card J) → X) :
        CodeSat H (WiredCode c d (fun i => (m i).map (Fintype.card J + ·))
          (NumberBlock f)) (List.ofFn u ++ v) ↔
        RealSat (DecodedModel c H) p a (Sum.elim (u ∘ e) (Lookup H.point v ∘ f)) := by
      rw [ih _ _ _ _ (lift_marks h u)]
      apply iff_of_eq
      apply congrArg (RealSat _ _ _)
      funext i
      rcases i with i|i
      · exact lookup_front H.point u v (e i)
      exact lookup_back H.point u v (f i)
    constructor
    · exact fun ⟨u,g⟩ => ⟨_,(step u).mp g⟩
    rintro ⟨b,g⟩
    refine ⟨b ∘ e.symm,(step _).mpr ?_⟩
    simpa [comp_assoc] using g

def WiredSentence (c : SymbolIndex L) {p : Bare L Empty} (d : Wiring p) :=
  WiredCode c d Empty.elim Empty.elim

theorem wired_sentence (c : SymbolIndex L) (H : CountModel X) {p : Bare L Empty} (d : Wiring p) :
    CodeSat H (WiredSentence c d) [] ↔ Interp (DecodedModel c H) p Empty.elim := by
  apply (wired_truth c H d Empty.elim Empty.elim [] Empty.elim (fun i => i.elim)).trans
  rw [show Lookup H.point [] ∘ (Empty.elim : Empty → ℕ) = Empty.elim by funext i; exact i.elim]
  exact Iff.rfl

end SparseFO
