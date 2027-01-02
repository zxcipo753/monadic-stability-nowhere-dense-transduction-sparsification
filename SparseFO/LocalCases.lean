module
public import SparseFO.LocalBoolean

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO

variable {P : Type} {q z : ℕ} {U V : Finset ℕ} {A B : Answer P} {F H : GTest P}
  {M : Ink P → Prop}

theorem budget_and (a : Budget M q U F) (b : Budget M q U H) :
    Budget M q U (fun G S v => F G S v ∧ H G S v) := by
  let f : Bool → GTest P := fun i => if i then H else F
  have all : ∀ i, Budget M q U (f i) := by
    intro i; cases i
    · exact a
    exact b
  have eq : (fun G S v => F G S v ∧ H G S v) = (fun G S v => ∀ i, f i G S v) := by
    funext G S v
    simp [f]
  rw [eq]
  exact .all all

theorem budget_sign (a : Budget M q U F) (p : Prop) :
    Budget M q U (fun G S v => F G S v ↔ p) := by
  by_cases e : p
  · simpa only [e,iff_true] using (show Budget M q U F from a)
  simpa only [e,iff_false] using (Budget.neg a)

theorem form_partition (test : ℕ → Answer P)
    (ready : ∀ i ∈ U, LocalForm q U (test i))
    (branch : ∀ V ⊆ U, ∃ B, LocalForm q U B ∧ ∀ G a, InGround G a U →
      (∀ i ∈ U, i ∈ V ↔ test i G a) → (B G a ↔ A G a)) : LocalForm q U A := by
  let J := ↥U.powerset
  have sub (v : J) := mem_powerset.mp v.property
  choose b hb correct using fun v : J => branch v.val (sub v)
  let f : J → Answer P := fun v G a => (∀ i : U, test i G a ↔ i.val ∈ v.val) ∧ b v G a
  have ok (v) : LocalForm q U (f v) :=
    form_and (form_all (f := fun i : U => fun G a => test i G a ↔ i.val ∈ v.val)
      fun i => form_sign (ready _ i.property) _) (hb v)
  apply form_congr (form_some ok)
  intro G a m
  constructor
  · rintro ⟨v,e,h⟩
    exact (correct v G a m (fun i hi => (e ⟨i,hi⟩).symm)).mp h
  intro hit
  let v : J := ⟨U.filter (fun i => test i G a),mem_powerset.mpr (filter_subset _ _)⟩
  have e (i) (hi : i ∈ U) : i ∈ v.val ↔ test i G a :=
    ⟨fun b => (mem_filter.mp b).2,fun b => mem_filter.mpr ⟨hi,b⟩⟩
  exact ⟨v,fun i => (e i i.property).symm,(correct v G a m e).mpr hit⟩

theorem updated_ground {G : Canvas P} {a : ℕ → G.X} (m : InGround G a U)
    (sub : V ⊆ U) (z) {x : G.X} (mx : G.live x) :
    InGround G (update a z x) (insert z V) := by
  intro i hi
  by_cases e : i = z
  · simpa [e] using mx
  rw [update_of_ne e]
  exact m _ (sub ((mem_insert.mp hi).resolve_left e))

theorem reduce_balls {G : Canvas P} {a : ℕ → G.X} {S : G.X → Prop}
    (m : InGround G a U) (balls : CoversBalls G a U (Radius q) S)
    (i) (hi : i ∈ U) : S (a i) :=
  balls i hi _ (within_longer (r := 0) ⟨m i hi,rfl⟩ (Nat.zero_le _))

theorem budget_at_next (a : Budget (Available P q) q U F) :
    Budget (Available P (q+1)) (q+1) U F :=
  budget_raise a (fun _ => available_next) (Nat.le_succ _)

end SparseFO
