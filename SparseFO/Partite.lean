module
public import SparseFO.Subsets
public import Mathlib.Data.Fintype.Option
public import Mathlib.Combinatorics.HalesJewett

@[expose] public section
open Combinatorics
namespace SparseFO

structure Pattern where
  l : ℕ
  r : ℕ
  bit : Fin l → Fin r → Bool

abbrev Place (A : Pattern) (n m : ℕ) := (Fin A.l → Fin n) × (Fin A.r → Fin m)
abbrev Labels (A : Pattern) (X : Type) := (Fin A.l → X) × (Fin A.r → X)
abbrev MatrixBit (n m : ℕ) (X : Type) := Fin n → Fin m → X → X → Bool
abbrev SlotMap (n m : ℕ) (X Y : Type) := (Fin n → X → Y) × (Fin m → X → Y)

variable {A B : Pattern} {n m : ℕ} {X Y Z : Type}

def Asc (p : Place A n m) := StrictMono p.1 ∧ StrictMono p.2

def Realizes (P : MatrixBit n m X) (p : Place A n m) (x : Labels A X) :=
  ∀ i j, P (p.1 i) (p.2 j) (x.1 i) (x.2 j) = A.bit i j

def MapsBits (P : MatrixBit n m X) (Q : MatrixBit n m Y) (f : SlotMap n m X Y) :=
  ∀ i j x y, Q i j (f.1 i x) (f.2 j y) = P i j x y

def Relabel (f : SlotMap n m X Y) (p : Place A n m) (x : Labels A X) : Labels A Y :=
  (fun i => f.1 (p.1 i) (x.1 i), fun j => f.2 (p.2 j) (x.2 j))

theorem realizes_map {P : MatrixBit n m X} {Q : MatrixBit n m Y} {f : SlotMap n m X Y}
    {p : Place A n m} {x : Labels A X} (h : MapsBits P Q f) (a : Realizes P p x) :
    Realizes Q p (Relabel f p x) :=
  fun i j => (h _ _ _ _).trans (a i j)

noncomputable def PickSlot {a : ℕ} (p : Fin a → Fin n) : Fin n → Option (Fin a) :=
  Function.extend p some (fun _ => none)

theorem pick_slot {a : ℕ} {p : Fin a → Fin n} (h : StrictMono p) (i : Fin a) :
    PickSlot p (p i) = some i :=
  h.injective.extend_apply _ _ _

theorem slot_inverse {a : ℕ} {p : Fin a → Fin n} (h : StrictMono p)
    {x : Fin n} {i : Fin a} (e : PickSlot p x = some i) : p i = x := by
  by_cases z : ∃ j, p j = x
  · obtain ⟨j,rfl⟩ := z
    rw [pick_slot h] at e
    rw [Option.some.inj e]
  · simp [PickSlot, Function.extend, z] at e

noncomputable def Prescribed (p : Place A n m) (i : Fin n) (j : Fin m) :=
  match PickSlot p.1 i, PickSlot p.2 j with
  | some a, some b => A.bit a b
  | _, _ => false

theorem prescribed_bit {p : Place A n m} (a : Asc p) (i : Fin A.l) (j : Fin A.r) :
    Prescribed p (p.1 i) (p.2 j) = A.bit i j := by
  simp [Prescribed, pick_slot a.1, pick_slot a.2]

variable {I : Type}

noncomputable def Consensus (b : Bool) (f : X → X → Bool) (s t : I → Option X) : Bool := by
  classical
  exact if ∀ k x y, s k = some x → t k = some y → f x y = b then b else !b

theorem consensus_eq (b : Bool) (f : X → X → Bool) (s t : I → Option X)
    (h : ∀ k x y, s k = some x → t k = some y → f x y = b) : Consensus b f s t = b := by
  unfold Consensus
  exact ite_eq_left h

theorem consensus_line (b : Bool) (f : X → X → Bool) (s t : I → Option X) (x y : X)
    (var : ∃ k, s k = some x ∧ t k = some y)
    (fix : ∀ k u v, s k = some u → t k = some v → f u v = b ∨ (u = x ∧ v = y)) :
    Consensus b f s t = f x y := by
  by_cases h : f x y = b
  · rw [h]
    apply consensus_eq
    intro k u v hu hv
    rcases fix k u v hu hv with eq | ⟨rfl,rfl⟩
    · exact eq
    · exact h
  · obtain ⟨k,hs,ht⟩ := var
    unfold Consensus
    split
    · rename_i all
      exact (h (all k x y hs ht)).elim
    · cases b <;> cases e : f x y <;> simp_all only [Bool.not_false, Bool.not_true,
        not_true_eq_false]

noncomputable def PowerBit (P : MatrixBit n m X) (p : Place A n m) (I : Type) :
    MatrixBit n m (I → Option X) := fun i j => Consensus (Prescribed p i j) (P i j)

abbrev Letter (P : MatrixBit n m X) (p : Place A n m) :=
  {x : Labels A X // Realizes P p x}

def WordLabels {P : MatrixBit n m X} {p : Place A n m} (w : I → Letter P p) :
    Labels A (I → Option X) :=
  (fun i k => some ((w k).val.1 i), fun j k => some ((w k).val.2 j))

theorem word_realizes {P : MatrixBit n m X} {p : Place A n m} (a : Asc p)
    (w : I → Letter P p) : Realizes (PowerBit P p I) p (WordLabels w) := by
  intro i j
  unfold PowerBit
  rw [prescribed_bit a]
  apply consensus_eq
  intro k x y hx hy
  cases Option.some.inj hx
  cases Option.some.inj hy
  exact (w k).property i j

noncomputable def SlotLine {P : MatrixBit n m X} {p : Place A n m}
    (l : Line (Letter P p) I) : SlotMap n m X (I → Option X) :=
  (fun i x k => match l.idxFun k with
    | none => some x
    | some w => (PickSlot p.1 i).map w.val.1,
   fun j y k => match l.idxFun k with
    | none => some y
    | some w => (PickSlot p.2 j).map w.val.2)

theorem line_preserves {P : MatrixBit n m X} {p : Place A n m} (a : Asc p)
    (l : Line (Letter P p) I) : MapsBits P (PowerBit P p I) (SlotLine l) := by
  intro i j x y
  apply consensus_line
  · obtain ⟨k,hk⟩ := l.proper
    exact ⟨k,by simp [SlotLine,hk]⟩
  · intro k u v hu hv
    cases e : l.idxFun k with
    | none =>
      right
      simp [SlotLine,e] at hu hv
      exact ⟨hu.symm,hv.symm⟩
    | some w =>
      left
      cases ei : PickSlot p.1 i with
      | none => simp [SlotLine,e,ei] at hu
      | some r =>
        cases ej : PickSlot p.2 j with
        | none => simp [SlotLine,e,ej] at hv
        | some s =>
          simp [SlotLine,e,ei,ej] at hu hv
          rw [← hu, ← hv, ← slot_inverse a.1 ei, ← slot_inverse a.2 ej, prescribed_bit a]
          exact w.property r s

theorem line_relabels {P : MatrixBit n m X} {p : Place A n m} (a : Asc p)
    (l : Line (Letter P p) I) (w : Letter P p) :
    Relabel (SlotLine l) p w.val = WordLabels (l w) := by
  apply Prod.ext <;> funext i k <;> cases e : l.idxFun k <;>
    simp [Relabel,SlotLine,WordLabels,e,pick_slot a.1,pick_slot a.2]

theorem one_placement [Finite X] (P : MatrixBit n m X) (p : Place A n m) (a : Asc p)
    (C : Type) [Finite C] :
    ∃ (Y : Type) (_ : Finite Y) (Q : MatrixBit n m Y),
      ∀ c : Labels A Y → C, ∃ f : SlotMap n m X Y, MapsBits P Q f ∧
        ∃ k, ∀ x, Realizes P p x → c (Relabel f p x) = k := by
  let := Fintype.ofFinite X
  obtain ⟨I,fi,h⟩ := Line.exists_mono_in_high_dimension (Letter P p) C
  refine ⟨I → Option X, inferInstance, PowerBit P p I, fun c => ?_⟩
  obtain ⟨l,k,hk⟩ := h (fun w => c (WordLabels w))
  refine ⟨SlotLine l,line_preserves a l,k,fun x hx => ?_⟩
  exact (congrArg c (line_relabels a l ⟨x,hx⟩)).trans (hk ⟨x,hx⟩)

theorem many_placements [Finite X] (P : MatrixBit n m X) (s : List (Place A n m))
    (C : Type) [Finite C] :
    ∃ (Y : Type) (_ : Finite Y) (Q : MatrixBit n m Y),
      ∀ c : Place A n m → Labels A Y → C, ∃ f : SlotMap n m X Y, MapsBits P Q f ∧
        ∀ p ∈ s, Asc p → ∃ k, ∀ x, Realizes P p x → c p (Relabel f p x) = k := by
  induction s with
  | nil =>
    exact ⟨X,inferInstance,P,fun _ => ⟨(fun _ => id,fun _ => id),fun _ _ _ _ => rfl,
      fun _ h => by simp at h⟩⟩
  | cons p s ih =>
    obtain ⟨Y,fi,Q,h⟩ := ih
    by_cases a : Asc p
    · obtain ⟨Z,fz,R,q⟩ := one_placement Q p a C
      refine ⟨Z,fz,R,fun c => ?_⟩
      obtain ⟨g,hg,k,hk⟩ := q (c p)
      obtain ⟨f,hf,mono⟩ := h (fun b y => c b (Relabel g b y))
      refine ⟨(fun i => g.1 i ∘ f.1 i,fun j => g.2 j ∘ f.2 j),
        fun i j x y => (hg _ _ _ _).trans (hf i j x y),?_⟩
      intro b hb ab
      rcases List.mem_cons.mp hb with rfl | hs
      · exact ⟨k,fun x hx => hk (Relabel f b x) (realizes_map hf hx)⟩
      · exact mono b hs ab
    · refine ⟨Y,fi,Q,fun c => ?_⟩
      obtain ⟨f,hf,mono⟩ := h c
      refine ⟨f,hf,?_⟩
      intro b hb ab
      rcases List.mem_cons.mp hb with rfl | hs
      · exact (a ab).elim
      · exact mono b hs ab

end SparseFO
