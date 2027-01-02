module
public import SparseFO.RedFormula

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {X B I T P : Type} {F : B → X → X → Prop} {d n k : ℕ}
  {π : X → X}

abbrev BoardIndex (n : ℕ) := Fin n × Fin n

def BoardBit (x y : BoardIndex n) := x.1 = y.1 ∨ x.2 = y.2

theorem board_spread (x y : BoardIndex n) (ne : x ≠ y)
    (bad : Finset (BoardIndex n)) (h : bad.card + 1 < n) :
    ∃ z ∉ bad, BoardBit x z ∧ ¬ BoardBit y z := by
  have miss (f : BoardIndex n → Fin n) (a : Fin n) :
      ∃ b : Fin n, b ∉ bad.image f ∧ b ≠ a := by
    have c : (insert a (bad.image f)).card < (univ : Finset (Fin n)).card := by
      rw [card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt (card_insert_le _ _) (lt_of_le_of_lt (Nat.add_le_add_right card_image_le _) h)
    obtain ⟨b,_,t⟩ := exists_mem_notMem_of_card_lt_card c
    simp only [mem_insert,not_or] at t
    exact ⟨b,t.2,t.1⟩
  by_cases e : y.1 = x.1
  · obtain ⟨a,t,u⟩ := miss Prod.fst y.1
    exact ⟨(a,x.2),fun g => t (mem_image_of_mem _ g),.inr rfl,
      fun v => ne (Prod.ext e.symm (v.resolve_left u.symm).symm)⟩
  obtain ⟨a,t,u⟩ := miss Prod.snd y.2
  exact ⟨(x.1,a),fun g => t (mem_image_of_mem _ g),.inl rfl,fun v => u (v.resolve_left e).symm⟩

theorem board_injective (p : X → X → Prop) (x y : BoardIndex n → X) (large : 1 < n)
    (h : ∀ i j, p (x i) (y j) ↔ BoardBit i j) : Injective x := by
  intro i j e
  by_contra ne
  obtain ⟨a,_,g,t⟩ := board_spread i j ne ∅ large
  exact t ((h j a).mp (e ▸ (h i a).mpr g))

theorem light_start [Fintype I] (x : I → X) (inj : Injective x) (pos : 1 ≤ k) (a : X) :
    (LoadAt x id a).card ≤ k :=
  le_trans (card_le_one.mpr fun _ h _ t => inj ((mem_filter.mp h).2.trans
    (mem_filter.mp t).2.symm)) pos

theorem board_collision [Fintype T] (r : RedMap F d π) (a : X) (m : ℕ)
    (x y : BoardIndex n → X) (small : Fintype.card T ≤ k)
    (heavy : k < (LoadAt x π a).card)
    (light : ∀ b, (LoadAt y π b).card ≤ k+k)
    (big : (d+1)^m * (k+k) + 1 < n)
    (few : RowsBy T (fun i : ↥(LoadAt x π a) =>
      fun j : {j // y j ∈ FarParts r {a} m} => BoardBit i.val j.val)) : False := by
  let s := Spread r {a} m
  let bad := s.biUnion (LoadAt y π)
  have z : bad.card ≤ (d+1)^m * (k+k) := by
    have e : s.card ≤ (d+1)^m := by simpa [s] using spread_size r {a} m
    apply le_trans card_biUnion_le
    apply le_trans (sum_le_sum (fun b _ => light b))
    simpa using Nat.mul_le_mul_right (k+k) e
  obtain ⟨f,t⟩ := few
  have inj : Injective f := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    obtain ⟨w,hw,u,v⟩ := board_spread _ _ ne bad (by omega)
    have out : y w ∈ FarParts r {a} m :=
      fun g => hw (mem_biUnion.mpr ⟨_,g,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
    exact v ((t i j eq ⟨w,out⟩).mp u)
  have c := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe] at c
  exact (not_le.mpr heavy) (le_trans c small)

def WidthClass (K : Structures L) (d : ℕ) :=
  ∀ X D, K X D → ∃ (B : Type) (F : B → X → X → Prop), BinaryBasis D F ∧ TwinWidthLE F d

def PointBit (D : StructureOn L X) (p : BlockFO L P 1 1) (M : P → Finset X) (x y : X) :=
  Evaluate D p M (fun _ => x) (fun _ => y)

theorem width_cut (d : ℕ) (p : BlockFO L P 1 1) :
    ∃ m, ∃ T : Type, Finite T ∧ ∀ {B X : Type} [Nonempty X] {F : B → X → X → Prop}
    {π : X → X} (r : RedMap F d π) (D : StructureOn L X), BinaryBasis D F →
    ∀ M a, ∀ {Y Z : Type} (f : Y → X) (g : Z → X), (∀ i, π (f i) = a) →
    (∀ j, g j ∈ FarParts r {a} m) → RowsBy T (fun i j => PointBit D p M (f i) (g j)) := by
  obtain ⟨m,h⟩ := red_formula d p
  obtain ⟨T,t,u⟩ := h 1
  refine ⟨m,T,t,?_⟩
  intro B X _ F π r D b M a Y Z f g e v
  apply u r D b M {a} (by simp) (fun i j =>
    Sum.elim (fun _ => f i) (fun _ => g j))
  rintro (i|i)
  · exact Or.inl ⟨fun y => ⟨_,mem_singleton.mpr (e y)⟩,fun _ _ => rfl⟩
  exact Or.inr (Or.inl ⟨fun z => ⟨_,v z⟩,fun _ _ => rfl⟩)

theorem width_dependent {K : Structures L} (bd : WidthClass K d) : MonadicallyDependent K := by
  apply matrices_dependent
  intro P _ p
  let q : BlockFO L P 1 1 := .subst id Sum.swap p
  obtain ⟨m,T,t,g⟩ := width_cut d p
  obtain ⟨l,U,u,f⟩ := width_cut d q
  let _ := Fintype.ofFinite T
  let _ := Fintype.ofFinite U
  let k := Fintype.card T + Fintype.card U + 1
  let n := (d+1)^m * (k+k) + (d+1)^l * (k+k) + k + 2
  have large : 1 < n := by unfold n; omega
  have pos : 1 ≤ k := by unfold k; omega
  let _ : NeZero n := ⟨by omega⟩
  by_contra none
  obtain ⟨X,D,⟨h,_⟩,M,a,b,w⟩ := matrix_unbounded none (@BoardBit n)
  obtain ⟨B,F,hD,con⟩ := bd X D h
  let x := fun i => a i 0
  let y := fun i => b i 0
  let _ : Nonempty X := ⟨x (0,0)⟩
  have e (i j) : PointBit D p M (x i) (y j) ↔ BoardBit i j := by
    unfold PointBit
    rw [show (fun _ : Fin 1 => x i) = a i by funext s; rw [Subsingleton.elim s 0],
        show (fun _ : Fin 1 => y j) = b j by funext s; rw [Subsingleton.elim s 0]]
    exact w _ _
  have z (i j) : PointBit D q M (y i) (x j) ↔ BoardBit i j := by
    have c : Sum.elim (fun _ : Fin 1 => y i) (fun _ : Fin 1 => x j) ∘ Sum.swap =
        Sum.elim (fun _ => x j) (fun _ => y i) := by funext s; cases s <;> rfl
    simp only [q,PointBit,Evaluate,RealSat,c,comp_id]
    exact (e j i).trans (or_congr eq_comm eq_comm)
  have enough : k < Fintype.card (BoardIndex n) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact lt_of_lt_of_le (show k < n by unfold n; omega) (Nat.le_mul_of_pos_right n (by omega))
  obtain ⟨π,r,c,v,s⟩ := first_heavy x y con k enough (fun a =>
    ⟨light_start x (board_injective _ _ _ large e) pos a,
     light_start y (board_injective _ _ _ large z) pos a⟩)
  rcases v with v|v
  · apply board_collision (T := T) r c m x y (by unfold k; omega) v (fun j => (s j).2)
      (by unfold n; omega)
    simp only [← e]
    exact g r D hD M c (fun i : ↥(LoadAt x π c) => x i.val) (fun j : {j // y j ∈ FarParts r {c} m} => y j.val)
      (fun i => (mem_filter.mp i.property).2) (fun j => j.property)
  apply board_collision (T := U) r c l y x (by unfold k; omega) v (fun j => (s j).1)
    (by unfold n; omega)
  simp only [← z]
  exact f r D hD M c (fun i : ↥(LoadAt y π c) => y i.val) (fun j : {j // x j ∈ FarParts r {c} l} => x j.val)
    (fun i => (mem_filter.mp i.property).2) (fun j => j.property)

end
end SparseFO
