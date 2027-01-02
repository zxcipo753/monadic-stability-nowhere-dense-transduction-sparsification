module
public import SparseFO.RackGraphQuote

@[expose] public section
open Function Finset
namespace SparseFO

open Encodable
variable {V J X : Type} {L : ℕ → Type}

abbrev RawCheck (V : Type) := (V → ℕ) → FormulaCode

def Accurate (H : CountModel X) (p : RawCheck V) (F : (V → X) → Prop) :=
  ∀ f v, CodeSat H (p f) v ↔ F (Lookup H.point v ∘ f)

def rFlip (p : RawCheck V) : RawCheck V := fun f => .neg (p f)
def rBoth (p q : RawCheck V) : RawCheck V := fun f => .both (p f) (q f)
def rAll [Fintype J] [Encodable J] (p : J → RawCheck V) : RawCheck V :=
  fun f => CodeAll (fun j => p j f)
    ((List.finRange (Fintype.card J)).map fintypeEquivFin.symm)
def rPick [Fintype J] [Encodable J] (p : J → RawCheck V) :=
  rFlip (rAll (fun i => rFlip (p i)))
def rBind [Fintype J] [Encodable J] (p : RawCheck (J ⊕ V)) : RawCheck V :=
  fun f => QuantifyBlock (Fintype.card J) (p (NumberBlock f))
def rWire (c : SymbolIndex L) {p : Bare L V} (w : Wiring p) : RawCheck V :=
  WiredCode c w Empty.elim

variable {H : CountModel X} {p q : RawCheck V} {F G : (V → X) → Prop}

theorem Accurate.flip (h : Accurate H p F) :
    Accurate H (rFlip p) (fun a => ¬ F a) := fun f v => not_congr (h f v)

theorem Accurate.both (h : Accurate H p F) (u : Accurate H q G) :
    Accurate H (rBoth p q) (fun a => F a ∧ G a) := fun f v => and_congr (h f v) (u f v)

theorem Accurate.iff (h : Accurate H p F) (e : ∀ a, F a ↔ G a) :
    Accurate H p G := fun f v => (h f v).trans (e _)

theorem Accurate.sub (h : Accurate H p F) (g : V → J) :
    Accurate H (fun f => p (f ∘ g)) (fun a : J → X => F (a ∘ g)) :=
  fun f v => h (f ∘ g) v

theorem acc_wire (H : CountModel X) (c : SymbolIndex L) {p : Bare L V} (w : Wiring p) :
    Accurate H (rWire c w) (Interp (DecodedModel c H) p) :=
  fun f v => wired_truth c H w Empty.elim f v Empty.elim (fun i => i.elim)

variable [Fintype J] [Encodable J]

theorem acc_all {p : J → RawCheck V} {F : J → (V → X) → Prop}
    (h : ∀ j, Accurate H (p j) (F j)) : Accurate H (rAll p) (fun a => ∀ j, F j a) := by
  intro f v
  rw [rAll,code_all]
  exact ⟨fun a j => (h j f v).mp (a j (List.mem_map.mpr
    ⟨fintypeEquivFin j,List.mem_finRange _,fintypeEquivFin.symm_apply_apply j⟩)),
    fun a j _ => (h j f v).mpr (a j)⟩

theorem acc_pick {p : J → RawCheck V} {F : J → (V → X) → Prop}
    (h : ∀ j, Accurate H (p j) (F j)) : Accurate H (rPick p) (fun a => ∃ j, F j a) :=
  (acc_all (fun j => (h j).flip)).flip.iff fun _ => by simp

theorem acc_bind {p : RawCheck (J ⊕ V)} {F : (J ⊕ V → X) → Prop}
    (h : Accurate H p F) : Accurate H (rBind p) (fun a => ∃ y, F (Sum.elim y a)) := by
  intro f v
  rw [rBind,quantify_block]
  let e : J ≃ Fin (Fintype.card J) := fintypeEquivFin
  have step (u : Fin (Fintype.card J) → X) :
      CodeSat H (p (NumberBlock f)) (List.ofFn u ++ v) ↔
        F (Sum.elim (u ∘ e) (Lookup H.point v ∘ f)) := by
    rw [h]
    apply iff_of_eq
    apply congrArg F
    funext i
    rcases i with i|i
    · exact lookup_front H.point u v (e i)
    exact lookup_back H.point u v (f i)
  refine ⟨fun ⟨u,g⟩ => ⟨_,(step u).mp g⟩,?_⟩
  rintro ⟨b,g⟩
  refine ⟨b ∘ e.symm,(step _).mpr ?_⟩
  simpa [comp_assoc] using g

end SparseFO
