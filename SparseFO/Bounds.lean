module
public import SparseFO.Minors
public import Mathlib.Computability.Halting
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
namespace SparseFO
open Nat.Partrec.Code Nat.Partrec Encodable Denumerable

def GraphRel {X : Type} (E : X → X → Prop) : Rel 2 X := fun t => E (t 0) (t 1)

/-- Input is vertex count paired with the ordered adjacency matrix. -/
noncomputable def GraphNumber {n : ℕ} (E : Fin n → Fin n → Prop) : ℕ := by
  classical
  exact Nat.pair n (encode (List.ofFn fun i => List.ofFn fun j => decide (E i j)))

def DecidesClass (d : Code) (K : Family 2) : Prop :=
  (∀ m, (eval d m).Dom) ∧ ∀ n (E : Fin n → Fin n → Prop), Simple E →
    (1 ∈ eval d (GraphNumber E) ↔ K _ (GraphRel E))

def AdjacencyBound (K : Family 2) (b : ℕ) : Prop :=
  ∀ (X : Type) [Finite X] (E : X → X → Prop), Simple E → K X (GraphRel E) →
    ∀ n, Ladder E n → n ≤ b

def Halted (e : Code) (k : ℕ) : Bool := (evaln k e 0).isSome

def FirstStage (e : Code) (k : ℕ) : Bool := Halted e k && !Halted e (k-1)

/-- All simple graphs of sizes 2k and 2k+1 at the first successful stage k.
No isomorphism test or side information about a time bound is needed. -/
def StageClass (e : Code) : Family 2 := fun X R =>
  (∃ E : X → X → Prop, Simple E ∧ R = GraphRel E) ∧ FirstStage e (Nat.card X / 2) = true

theorem halted_mono (e : Code) {i j : ℕ} (h : i ≤ j) (hi : Halted e i = true) :
    Halted e j = true := by
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hi
  exact Option.isSome_iff_exists.mpr ⟨x,evaln_mono h (c := e) (n := 0) hx⟩

theorem first_unique (e : Code) {k l : ℕ} (hk : FirstStage e k = true)
    (hl : FirstStage e l = true) : k = l := by
  simp only [FirstStage, Bool.and_eq_true, Bool.not_eq_true'] at hk hl
  rcases lt_trichotomy k l with h|h|h
  · have := halted_mono e (show k ≤ l-1 by omega) hk.1
    simp [hl.2] at this
  · exact h
  · have := halted_mono e (show l ≤ k-1 by omega) hl.1
    simp [hk.2] at this

theorem bounded_stable {k : ℕ} {K : Family k} (b : ℕ)
    (small : ∀ (X : Type) [Finite X] (R : Rel k X), K X R → Nat.card X ≤ b) :
    MonadicallyStable K := by
  classical
  intro c p _ dom edge all
  obtain ⟨X,hX,R,hR,_,e,_⟩ := all (c*b+1)
  let _ := Fintype.ofFinite X
  have inj : Function.Injective (fun i : Fin (c*b+1) => (e (.inl i)).val) :=
    Subtype.val_injective.comp (e.injective.comp Sum.inl_injective)
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,← Nat.card_eq_fintype_card] at h
  exact (Nat.lt_succ_self _).not_ge (h.trans (Nat.mul_le_mul_left c (small X R hR)))

theorem stage_stable (e : Code) : MonadicallyStable (StageClass e) := by
  by_cases h : ∃ k, FirstStage e k = true
  · obtain ⟨k,hk⟩ := h
    apply bounded_stable (2*k+1)
    intro X _ R hR
    have := first_unique e hR.2 hk
    omega
  · exact bounded_stable 0 fun _ _ _ hR => (h ⟨_,hR.2⟩).elim

theorem stage_decider :
    ∃ d : Code → Code, Computable d ∧ ∀ e, DecidesClass (d e) (StageClass e) := by
  let machine := fun m : ℕ => ofNat Code m.unpair.1
  let time := fun m : ℕ => m.unpair.2.unpair.1 / 2
  have hc : Primrec machine := (Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair)
  have ht : Primrec time := Primrec.nat_div.comp
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))) (.const 2)
  have sim (f : ℕ → ℕ) (hf : Primrec f) : Primrec fun m => Halted (machine m) (f m) :=
    Primrec.option_isSome.comp (primrec_evaln.comp ((hf.pair hc).pair (.const 0)))
  let run := fun m => bif FirstStage (machine m) (time m) then 1 else (0 : ℕ)
  have pr : Primrec run := Primrec.cond
    ((Primrec.dom_bool₂ fun a b => a && !b).comp (sim time ht)
      (sim _ (Primrec.nat_sub.comp ht (.const 1)))) (.const 1) (.const 0)
  obtain ⟨d,hd⟩ := Code.exists_code.mp (Partrec.nat_iff.mp pr.to_comp.partrec)
  refine ⟨fun e => curry d (encode e), (primrec₂_curry.comp (.const d) .encode).to_comp, ?_⟩
  intro e
  constructor
  · intro m
    rw [eval_curry,hd]
    exact Part.some_dom _
  intro n E hE
  rw [eval_curry,hd]
  change (1 ∈ Part.some (run _)) ↔ _
  have h : ∃ F, Simple F ∧ GraphRel E = GraphRel F := ⟨E,hE,rfl⟩
  simp only [StageClass, h, true_and, run, machine, time, GraphNumber, Nat.unpair_pair,
    ofNat_encode, Nat.card_eq_fintype_card, Fintype.card_fin]
  cases FirstStage e (n / 2) <;> simp

theorem stage_bound {e : Code} {b : ℕ} (hb : AdjacencyBound (StageClass e) b) :
    (eval e 0).Dom ↔ Halted e b = true := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp h
    obtain ⟨k,hk⟩ := evaln_complete.mp hx
    have ht : ∃ t, Halted e t = true := ⟨k,Option.isSome_iff_exists.mpr ⟨x,hk⟩⟩
    let t := Nat.find ht
    have pos : 0 < t := by
      obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (Nat.find_spec ht)
      exact evaln_bound (c := e) (n := 0) (x := y) hy
    have hfirst : FirstStage e t = true := by
      have hprev := Nat.find_min ht (show t-1 < t by omega)
      simp [FirstStage,show Halted e t = true from Nat.find_spec ht,hprev]
    have hs : Simple (Half t) := by
      constructor
      · rintro (i|i) <;> exact id
      · rintro (i|i) (j|j) <;> exact id
    have mem : StageClass e _ (GraphRel (Half t)) := by
      refine ⟨⟨_,hs,rfl⟩,?_⟩
      rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin,show (t+t)/2 = t by omega]
      exact hfirst
    exact halted_mono e (hb _ _ hs mem t ⟨Sum.inl,Sum.inr,fun _ _ => Iff.rfl⟩) (Nat.find_spec ht)
  · intro h
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
    exact Part.dom_iff_mem.mpr ⟨x,evaln_sound (k := b) hx⟩

/-- The proposed extractor may diverge on every input outside its promise. -/
theorem no_ladder_algorithm :
    ¬ ∃ F : Code →. ℕ, Partrec F ∧ ∀ d K, DecidesClass d K → MonadicallyStable K →
      ∃ b, b ∈ F d ∧ AdjacencyBound K b := by
  rintro ⟨F,hF,correct⟩
  obtain ⟨d,hd,dec⟩ := stage_decider
  choose b hb using fun e => correct (d e) _ (dec e) (stage_stable e)
  have cb : Computable b := (hF.comp hd).of_eq_tot fun e => (hb e).1
  have sim : Computable fun e => Halted e (b e) :=
    Primrec.option_isSome.to_comp.comp
      (primrec_evaln.to_comp.comp ((cb.pair .id).pair (.const 0)))
  apply ComputablePred.halting_problem 0
  have hp : ComputablePred fun e => Halted e (b e) = true :=
    ⟨inferInstance,sim.of_eq fun _ => by simp⟩
  exact hp.of_eq fun e => (stage_bound (hb e).2).symm

end SparseFO
