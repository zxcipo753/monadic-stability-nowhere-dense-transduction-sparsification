module
public import SparseFO.OrderedBlocks

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} {G : X → X → Prop} {r : ℕ} {l : List X} {B : List (List X)}

def InitialBit (q : X → Prop) (l : List X) := if Begins q l then 1 else 0

theorem initial_bit (q : X → Prop) (l : List X) :
    Starts q False l = InitialBit q l + Starts q True l := by
  cases l with
  | nil => simp [Starts,InitialBit,Begins]
  | cons x l => by_cases h : q x <;> simp [Starts,InitialBit,Begins,h]

theorem starts_join (q : X → Prop) (p : Prop) (a b : List X) :
    Starts q p a + Starts q True b ≤ Starts q p (a ++ b) := by
  induction a generalizing p with
  | nil =>
    by_cases h : p
    · simp [Starts,h]
    simp only [Starts,zero_add,List.nil_append,show p = False from propext (iff_false_intro h)]
    rw [initial_bit]
    omega
  | cons x a ih =>
    rw [List.cons_append,Starts,Starts,add_assoc]
    exact Nat.add_le_add_left (ih _) _

theorem starts_hit (q : X → Prop) (a : List X) (h : ∃ x ∈ a, q x) :
    0 < Starts q False a := by
  induction a with
  | nil => simp at h
  | cons x a ih =>
    by_cases t : q x
    · simp [Starts,t]
    have e : q x = False := propext (iff_false_intro t)
    rw [Starts,e]
    simp only [and_false,↓reduceIte,zero_add]
    obtain ⟨y,b,u⟩ := h
    exact ih ⟨y,(List.mem_cons.mp b).resolve_left (by rintro rfl; contradiction),u⟩

theorem starts_mono_tail (q : X → Prop) (a b : List X) :
    Starts q False b ≤ Starts q False (a ++ b) := by
  induction a with
  | nil => exact le_rfl
  | cons x a ih =>
    rw [List.cons_append,Starts]
    by_cases h : q x
    · rw [initial_bit q (a ++ b)] at ih
      rw [show q x = True from propext (iff_true_intro h)]
      simp only [not_false_eq_true,and_self,↓reduceIte]
      exact ih.trans (Nat.add_le_add_right (by unfold InitialBit; split <;> omega) _)
    rw [show q x = False from propext (iff_false_intro h)]
    exact ih.trans (Nat.le_add_left _ _)

def BlockLoadAt (G : X → X → Prop) (r : ℕ) (B : List (List X)) (z : X) :=
  (B.filter fun a => decide (Enlarged G r a z)).length

theorem overlap_bit (s : Simple G) (h : BallBlocks G r l B) (z : X) :
    BlockLoadAt G r B z + InitialBit (fun x => ClosedBall G r x z) l ≤
      2*Starts (fun x => ClosedBall G r x z) False l := by
  let q := fun x => ClosedBall G r x z
  induction h with
  | done => simp [BlockLoadAt,InitialBit,Begins,Starts]
  | step v a b B near stop _ ih =>
    change BlockLoadAt G r B z + InitialBit q b ≤ 2*Starts q False b at ih
    have notBoth : ¬ (q v ∧ Begins q b) := by
      rintro ⟨t,u⟩
      apply stop
      cases b with
      | nil => exact False.elim u
      | cons x b =>
        change ClosedBall G r x z at u
        exact path_plus t (path_back s u) (by omega)
    have bits : InitialBit q ((v::a) ++ b) + InitialBit q b ≤ 1 := by
      have eq : Begins q (v::(a ++ b)) = q v := rfl
      by_cases t : q v
      · have u : ¬ Begins q b := fun i => notBoth ⟨t,i⟩
        simp [InitialBit,eq,t,u]
      by_cases u : Begins q b <;> simp [InitialBit,eq,t,u]
    by_cases hit : Enlarged G r (v::a) z
    · have step : BlockLoadAt G r ((v::a)::B) z = BlockLoadAt G r B z + 1 := by simp [BlockLoadAt,hit]
      rw [step]
      have c := starts_hit q (v::a) hit
      have j := starts_join q False (v::a) b
      rw [initial_bit q b] at ih
      change BlockLoadAt G r B z + 1 + InitialBit q ((v::a) ++ b) ≤ 2*Starts q False ((v::a) ++ b)
      omega
    have step : BlockLoadAt G r ((v::a)::B) z = BlockLoadAt G r B z := by simp [BlockLoadAt,hit]
    have no : ¬ q v := fun e => hit ⟨v,by simp,e⟩
    rw [step]
    have zero : InitialBit q ((v::a) ++ b) = 0 := by simp [InitialBit,Begins,no]
    change BlockLoadAt G r B z + InitialBit q ((v::a) ++ b) ≤ 2*Starts q False ((v::a) ++ b)
    have j := starts_mono_tail q (v::a) b
    omega

end
end SparseFO
