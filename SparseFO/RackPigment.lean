module
public import SparseFO.RackNumericalCut

@[expose] public section
open Function Finset
namespace SparseFO

open Encodable
attribute [local instance] Encodable.decidableEqOfEncodable
variable {L : ℕ → Type} {I A V P J X Y : Type} {H : CountModel X}
    {d : CodeDeck L I A} {R : I → (A → X) → Y → Prop} {D : StructureOn L Y}

def pigId [Encodable P] [Encodable I] (p : P) (i : I) := 2 * encode (p,i) + 1

def listA [Fintype A] [Encodable A] (w : A → X) :=
  List.ofFn (w ∘ fintypeEquivFin.symm)

theorem listA_inj [Fintype A] [Encodable A] : Injective (listA (X := X) (A := A)) := by
  intro u v e
  have t := List.ofFn_injective e
  funext a
  simpa using congrFun t (fintypeEquivFin a)

variable [Fintype A] [Encodable A] [Encodable I] [Encodable P]

def pigment (H : CountModel X) (R : I → (A → X) → Y → Prop) (p : P) : Set Y :=
  fun y => ∃ i w, R i w y ∧ H.pred (pigId p i) (listA w)

def colorOver (H : CountModel X) (R : I → (A → X) → Y → Prop) (M : P → Set Y) :
    CountModel X where
  point := H.point
  func := H.func
  pred r l := if r % 2 = 0 then H.pred r l else
    ∃ (p : P) (i : I) (w : A → X), pigId p i = r ∧ listA w = l ∧ ∃ y, R i w y ∧ M p y

theorem even_over (R : I → (A → X) → Y → Prop) (M : P → Set Y) (k : ℕ) (l : List X) :
    (colorOver H R M).pred (2*k) l ↔ H.pred (2*k) l := by
  simp [colorOver]

theorem color_over (M : P → Set Y) (onto : ∀ y, ∃ i w, R i w y)
    (unique : ∀ i w y z, R i w y → R i w z → y = z) :
    pigment (colorOver H R M) R = M := by
  funext p
  ext y
  change (∃ i w, R i w y ∧ (colorOver H R M).pred (pigId p i) (listA w)) ↔ M p y
  have odd (i : I) : ¬ pigId p i % 2 = 0 := by unfold pigId; omega
  simp only [colorOver,ite_eq_right (odd _)]
  constructor
  · rintro ⟨i,w,hy,q,j,v,e,t,z,hz,m⟩
    unfold pigId at e
    have f : (q,j) = (p,i) := encode_injective (by omega)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
    have := listA_inj t
    subst v
    rwa [unique _ _ _ _ hy hz]
  intro m
  obtain ⟨i,w,u⟩ := onto y
  exact ⟨i,w,u,p,i,w,rfl,rfl,y,u,m⟩

def pigmentCell (p : P) (i : I) : RawCheck A := fun f => .rel (pigId p i) (listA f)

theorem pigment_cell (p : P) (i : I) : Accurate H (pigmentCell (A := A) p i)
    (fun w => H.pred (pigId p i) (listA w)) := by
  intro f u
  rw [pigmentCell,CodeSat,listA,args_of_fn]
  exact Iff.rfl

variable [Fintype I]

def readPigment (d : CodeDeck L I A) (p : P) (i : I) : RawCheck A :=
  rPick fun j : I => rBind (J := A) (rBoth
    (fun f => d.domain j (f ∘ Sum.inl))
    (rBoth (fun f => pigmentCell p j (f ∘ Sum.inl))
      (fun f => d.equal (AtTwo j i) (fun z => f (Sum.elim (fun _ => .inl z.2)
        (fun _ => .inr z.2) z.1)))))

theorem GoodDeck.pig (g : GoodDeck H d R D) (p : P) (i : I) (f : A → ℕ)
    (u : List X) (y : Y) (rep : R i (Lookup H.point u ∘ f) y) :
    CodeSat H (readPigment d p i f) u ↔ pigment H R p y := by
  rw [readPigment,sat_rPick]
  simp only [sat_rBind,rBoth,CodeSat]
  have lookup (w : A → X) :
      Lookup H.point (putBlock u w) ∘ (NumberBlock f ∘ Sum.inl) = w := by
    rw [← comp_assoc,put_block]; rfl
  have eq (j : I) (w : A → X) (z : Y) (e : R j w z) :
      CodeSat H (d.equal (AtTwo j i) (fun t => NumberBlock f
        (Sum.elim (fun _ => .inl t.2) (fun _ => .inr t.2) t.1))) (putBlock u w) ↔ z = y := by
    apply g.equal _ _ _ (AtTwo z y)
    rintro (⟨⟩|⟨⟩)
    · exact (show R j (Lookup H.point (putBlock u w) ∘ (NumberBlock f ∘ Sum.inl)) z from
        by rw [lookup]; exact e)
    have l : Lookup H.point (putBlock u w) ∘ (NumberBlock (J := A) f ∘ Sum.inr) = Lookup H.point u ∘ f := by
      rw [← comp_assoc,put_block]; rfl
    exact (show R i (Lookup H.point (putBlock u w) ∘ (NumberBlock (J := A) f ∘ Sum.inr)) y from
      by rw [l]; exact rep)
  constructor
  · rintro ⟨j,w,a,b,c⟩
    rw [g.domain j _ _,lookup] at a
    rw [pigment_cell p j _ _,lookup] at b
    obtain ⟨z,t⟩ := a
    exact ⟨j,w,(eq j w z t).mp c ▸ t,b⟩
  rintro ⟨j,w,t,b⟩
  exact ⟨j,w,(g.domain _ _ _).mpr (by rw [lookup]; exact ⟨_,t⟩),
    (pigment_cell (H := H) (A := A) p j _ _).mpr (by rw [lookup]; exact b),(eq j w y t).mpr rfl⟩

end SparseFO
