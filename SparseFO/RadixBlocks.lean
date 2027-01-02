module
public import SparseFO.RadixMarks

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {I A P V X : Type} [Fintype I] [Fintype A]
    [Encodable I] [Encodable A] {m : ℕ}

def someRow (f : I → RealFO L P (A ⊕ V)) : RealFO L P V :=
  .neg (.allOf fun i => .neg (.ex (f i)))

theorem some_row (D : StructureOn L (Fin m)) (M : P → Finset (Fin m)) (v : V → Fin m)
    (f : I → RealFO L P (A ⊕ V)) :
    RealSat D (someRow f) M v ↔ ∃ j, RealSat D (f (radixOrder I A m j).1) M
      (Sum.elim (radixOrder I A m j).2 v) := by
  change (¬ ∀ i, ¬ ∃ a, RealSat D (f i) M (Sum.elim a v)) ↔ _
  simp only [not_forall,not_not]
  constructor
  · rintro ⟨i,a,h⟩
    exact ⟨(radixOrder I A m).symm (i,a),by rw [Equiv.apply_symm_apply]; exact h⟩
  rintro ⟨j,h⟩
  exact ⟨_,_,h⟩

def liftBare (p : Bare L V) : RealFO L P V := .subst Empty.elim id p

theorem lift_bare (D : StructureOn L X) (M : P → Finset X) (v : V → X)
    (p : Bare L V) : RealSat D (liftBare p) M v ↔ Interp D p v := by
  have e : M ∘ Empty.elim = (Empty.elim : Empty → Finset X) := funext fun i => i.elim
  simp only [liftBare,RealSat,e,Function.comp_id,Interp]

abbrev WindowLabels (I A : Type) := (Bool × CutLabel I A) ⊕ A

def windowMarks (l u : ℕ) (p : A → Finset (Fin m)) :
    WindowLabels I A → Finset (Fin m) :=
  Sum.elim (fun z => cutSets (if z.1 then u else l) z.2) p

def boundary (b : Bool) (i : I) : RealFO L (WindowLabels I A) A :=
  .subst (fun j => .inl (b,j)) id (cutTest i)

theorem boundary_at (D : StructureOn L (Fin m)) (x : Fin m) (l u : ℕ)
    (p : A → Finset (Fin m)) (b : Bool) (k : Fin (Fintype.card I * m^Fintype.card A)) :
    RealSat D (boundary b (radixOrder I A m k).1) (windowMarks l u p)
      (radixOrder I A m k).2 ↔ k.val < (if b then u else l) := by
  have t := cut_test D (radixOrder I A m k).1 (radixOrder I A m k).2 x (if b then u else l)
  rw [Prod.mk.eta,Equiv.symm_apply_apply] at t
  exact t

end SparseFO
