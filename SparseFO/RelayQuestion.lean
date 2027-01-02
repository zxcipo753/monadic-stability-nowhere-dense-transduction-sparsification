module
public import SparseFO.RelayBlock

@[expose] public section
open Function Finset
namespace SparseFO


open Encodable
variable {L : ℕ → Type} {T P V J I X Y : Type} {n : ℕ} (R : GraphReader L T)

def relayNames [Fintype I] [Encodable I] (b : V → Fin n) : I ⊕ V → Fin (n+Fintype.card I) :=
  frontSlots n _ ∘ Sum.map fintypeEquivFin b

def relay : {J V : Type} → {p : RealFO L J V} → Wiring p →
    (J → P) → {n : ℕ} → (V → Fin n) → GraphQuestion (T ⊕ P) n
  | _,_,_,@Wiring.eq _ _ _ i j,_,_,b => .eq (b i) (b j)
  | _,_,_,@Wiring.atom _ _ _ _ r v,_,_,b => Recolor Sum.inl (shiftQuery (b ∘ v) (R.read _ r))
  | _,_,_,@Wiring.mark _ _ _ u i,g,_,b => .unary (.inr (g u)) (b i)
  | _,_,_,.neg d,g,_,b => .neg (relay d g b)
  | _,_,_,.conj d e,g,_,b => .conj (relay d g b) (relay e g b)
  | _,_,_,@Wiring.allOf _ _ _ A _ _ _ d,g,_,b =>
      Conjoin (fun i => relay (d i) g b) (dictionary A)
  | _,_,_,@Wiring.ex _ _ _ A _ _ _ d,g,_,b =>
      bindFront R (Fintype.card A) (relay d g (relayNames b))
  | _,_,_,@Wiring.subst _ _ _ _ _ u w _ d,g,_,b => relay d (g ∘ u) (b ∘ w)

theorem front_values {k : ℕ} (v : Fin k → Y) (a : Fin n → Y) :
    ∃ y : Fin (n+k) → Y, (∀ i, y (frontSlots n k (.inl i)) = v i) ∧
      ∀ i, y (frontSlots n k (.inr i)) = a i := by
  induction k with
  | zero => exact ⟨a,fun i => i.elim0,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨y,h,g⟩ := ih (v ∘ Fin.succ)
    refine ⟨Fin.cons (v 0) y,?_,fun i => by simpa [frontSlots] using g i⟩
    intro i
    cases i using Fin.cases with
    | zero => simp [frontSlots]
    | succ i => simpa [frontSlots] using h i

theorem relay_truth {D : StructureOn L X} {G : Facts T Unit Empty Y} {f : X → Y}
    (h : CorrectGraph G R D f) (M : P → Finset X) {p : RealFO L J V} (d : Wiring p)
    (g : J → P) (b : V → Fin n) (v : V → X) (a : Fin n → Y)
    (e : ∀ i, a (b i) = f (v i)) :
    Sat (markedHost G f M) (relay R d g b) a ↔ RealSat D p (M ∘ g) v := by
  induction d generalizing n with
  | eq => simp only [relay,Sat,RealSat,e,h.1.eq_iff]
  | @atom _ _ k r w =>
    apply (shift_host G f M (R.read k r) (b ∘ w) a).trans
    rw [show a ∘ (b ∘ w) = f ∘ (v ∘ w) from funext fun j => e (w j)]
    exact h.2.2 _ _ _
  | @mark _ _ j i =>
    change (∃ x ∈ M (g j), f x = a (b i)) ↔ v i ∈ M (g j)
    simp [e,h.1.eq_iff]
  | neg _ ih => exact not_congr (ih g b v a e)
  | conj _ _ ih jh => exact and_congr (ih g b v a e) (jh g b v a e)
  | @allOf _ _ A _ _ _ d ih =>
    rw [relay,conjoin_sat,RealSat]
    exact ⟨fun t i => (ih i g b v a e).mp (t i (dictionary_full i)),
      fun t i _ => (ih i g b v a e).mpr (t i)⟩
  | @subst _ _ _ _ u w _ _ ih => exact ih _ _ (v ∘ w) a (fun i => e (w i))
  | @ex _ _ A _ _ _ d ih =>
    rw [relay,front_block R h,RealSat]
    let E : A ≃ Fin (Fintype.card A) := fintypeEquivFin
    constructor
    · rintro ⟨w,z,r,s,t⟩
      refine ⟨w ∘ E,(ih g (relayNames b) _ z ?_).mp t⟩
      rintro (i|i)
      · exact r (E i)
      exact (s (b i)).trans (e i)
    rintro ⟨w,t⟩
    let u := w ∘ E.symm
    have z : ∃ y : Fin (n+Fintype.card A) → Y,
        (∀ i, y (frontSlots n _ (.inl i)) = f (u i)) ∧
        (∀ i, y (frontSlots n _ (.inr i)) = a i) := front_values (f ∘ u) a
    obtain ⟨y,r,s⟩ := z
    refine ⟨u,y,r,s,(ih g _ (Sum.elim w v) y ?_).mpr t⟩
    rintro (i|i)
    · simpa [relayNames,u,E] using r (E i)
    exact (s (b i)).trans (e i)

end SparseFO
