module
public import SparseFO.RackPlotFrame

@[expose] public section
open Function Finset
namespace SparseFO
open scoped Classical
open Encodable
variable {L : ℕ → Type} {I A U B X V : Type} [DecidableEq I] [Fintype A] [Encodable A]
    {P : SortBook L I A} {D : StructureOn L X}

def plotFormula (A : Type) [Fintype A] [Encodable A] :
    CodeFormula (PlotLang A) Unit (Fintype.card A) :=
  .conj (.allOf fun i => .mark () (.inr i))
    (.atom (fintypeEquivFin : Unit ⊕ A ≃ _) (Sum.map id fintypeEquivFin ∘ fintypeEquivFin.symm))

def plotCode (A : Type) [Fintype A] [Encodable A] : Wiring (plotFormula A) :=
  .conj (.allOf fun _ => .mark) .atom

theorem plot_formula (S : Finset (QNode P D)) (y : QNode P D)
    (v : Fin (Fintype.card A) → QNode P D) :
    IsCode (plotStructure P D) (plotFormula A) (fun _ => S) y v ↔
      (∀ i, v i ∈ S) ∧ (QLift P (plotTable P)).run D
        (Sum.elim (Point y) (v ∘ fintypeEquivFin)) := by
  apply and_congr Iff.rfl
  apply iff_of_eq
  apply congrArg ((QLift P (plotTable P)).run D)
  funext j
  cases j <;> simp [Point]

theorem plot_disjoint [Fintype X] (B : Finset (QNode P D)) (i : I)
    (tag : ∀ y ∈ B, y.1 = i) :
    let S := univ.image (QReal P D)
    DisjointCodes S B (IsCode (plotStructure P D) (plotFormula A) (fun _ => S)) := by
  classical
  intro S
  let e : A ≃ Fin (Fintype.card A) := fintypeEquivFin
  refine ⟨?_,fun _ _ _ t => ((plot_formula _ _ _).mp t).1,?_⟩
  · intro y _
    obtain ⟨w,h⟩ := code_onto P y
    refine ⟨QReal P D ∘ w ∘ e.symm,(plot_formula _ _ _).mpr
      ⟨fun _ => mem_image_of_mem _ (mem_univ _),?_⟩⟩
    have eq : (QReal P D ∘ w ∘ e.symm) ∘ e = QReal P D ∘ w := by funext a; simp
    rw [show (fintypeEquivFin : A ≃ _) = e by rfl,eq]
    exact (plot_correct y w).mpr h
  intro y a z b v u t
  obtain ⟨inc,g⟩ := (plot_formula _ _ _).mp u
  have l := ((plot_formula _ _ _).mp t).2
  choose w _ hw using fun j => mem_image.mp (inc (e j))
  have eq : v ∘ fintypeEquivFin = QReal P D ∘ w := (funext hw).symm
  rw [eq,plot_correct,tag y a] at g
  rw [eq,plot_correct,tag z b] at l
  exact code_single P g l

end SparseFO
