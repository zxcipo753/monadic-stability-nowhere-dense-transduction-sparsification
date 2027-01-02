module
public import SparseFO.RackCharts

@[expose] public section
open Function Finset
namespace SparseFO

open Encodable
attribute [local instance] Encodable.decidableEqOfEncodable
variable {L : ℕ → Type} {I A V P J X Y : Type} {H : CountModel X}
    {d : CodeDeck L I A} {R : I → (A → X) → Y → Prop} {D : StructureOn L Y}

variable [Fintype J] [Encodable J]

theorem sat_rAll (p : J → RawCheck V) (f : V → ℕ) (u : List X) :
    CodeSat H (rAll p f) u ↔ ∀ j, CodeSat H (p j f) u := by
  rw [rAll,code_all]
  exact ⟨fun a j => a j (List.mem_map.mpr
    ⟨fintypeEquivFin j,List.mem_finRange _,fintypeEquivFin.symm_apply_apply j⟩),fun a j _ => a j⟩

theorem sat_rPick (p : J → RawCheck V) (f : V → ℕ) (u : List X) :
    CodeSat H (rPick p f) u ↔ ∃ j, CodeSat H (p j f) u := by
  simp only [rPick,rFlip,CodeSat,sat_rAll,not_forall,not_not]

def putBlock (u : List X) (w : J → X) :=
  List.ofFn (w ∘ (fintypeEquivFin (α := J)).symm) ++ u

theorem sat_rBind (p : RawCheck (J ⊕ V)) (f : V → ℕ) (u : List X) :
    CodeSat H (rBind p f) u ↔ ∃ y : J → X, CodeSat H (p (NumberBlock f)) (putBlock u y) := by
  rw [rBind,quantify_block]
  refine ⟨fun ⟨w,g⟩ => ⟨w ∘ fintypeEquivFin,?_⟩,fun ⟨_,h⟩ => ⟨_,h⟩⟩
  simpa [putBlock,comp_assoc] using g

theorem put_block (x : X) (f : V → ℕ) (u : List X) (w : J → X) :
    Lookup x (putBlock u w) ∘ NumberBlock f = Sum.elim w (Lookup x u ∘ f) := by
  let e : J ≃ Fin (Fintype.card J) := fintypeEquivFin
  funext i
  rcases i with i|i
  · exact (lookup_front x (w ∘ e.symm) u (e i)).trans (congrArg w (e.symm_apply_apply i))
  exact lookup_back x (w ∘ e.symm) u (f i)

variable [Fintype I] [Encodable I] [Fintype A] [Encodable A]

theorem GoodDeck.bind (g : GoodDeck H d R D) (t : V → I)
    {p : (J ⊕ V → I) → RawCheck ((J ⊕ V) × A)} {F : (J ⊕ V → Y) → Prop}
    (h : ∀ s, AccurateOn H R s (p s) F) :
    AccurateOn H R t (deckBind d t p) (fun v => ∃ b, F (Sum.elim b v)) := by
  intro f u v e
  rw [deckBind,sat_rPick]
  simp only [sat_rBind,rBoth,CodeSat,sat_rAll]
  have legal (s : J → I) (y : J × A → X) (j : J) :
      CodeSat H (d.domain (s j) (fun a => NumberBlock f (.inl (j,a)))) (putBlock u y) ↔
        ∃ z, R (s j) (fun a => y (j,a)) z := by
    apply (g.domain _ _ _).trans
    have eq : Lookup H.point (putBlock u y) ∘ (fun a => NumberBlock f (.inl (j,a))) =
        fun a => y (j,a) := funext fun a => congrFun (put_block H.point f u y) (.inl (j,a))
    rw [eq]
  have prop (s : J → I) (y : J × A → X) (b : J → Y) (good : ∀ j, R (s j) (fun a => y (j,a)) (b j)) :
      CodeSat H (p (Sum.elim s t) (NumberBlock f ∘ joinSides)) (putBlock u y) ↔ F (Sum.elim b v) := by
    apply h
    rw [← comp_assoc,put_block]
    rintro (j|i)
    · exact good j
    exact e i
  constructor
  · rintro ⟨s,y,l,z⟩
    choose b hb using fun j => (legal s y j).mp (l j)
    exact ⟨b,(prop s y b hb).mp z⟩
  rintro ⟨b,hb⟩
  choose s w hw using fun j => g.onto (b j)
  let y := fun z : J × A => w z.1 z.2
  exact ⟨s,y,fun j => (legal s y j).mpr ⟨_,hw j⟩,(prop s y b hw).mpr hb⟩

end SparseFO
