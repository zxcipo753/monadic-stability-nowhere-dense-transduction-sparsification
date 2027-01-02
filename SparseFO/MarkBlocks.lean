module
public import SparseFO.MarkChildren

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {P J : Type} {n Q k i l h : ℕ} {E : Fin n → Fin n → Prop} {S C : Finset (Fin n)}

def layer (s : Simple E) (S : Finset (Fin n)) (A : P → Fin n → Prop) : Canvas P :=
  ⟨Fin n,E,s,(· ∈ S),A⟩

structure CutNames (C T : Finset (Fin n)) (k : ℕ) where
  point : Fin k → Fin n
  mem : ∀ i, point i ∈ C
  residual : ∀ x, x ∈ T ↔ x ∈ C ∧ x ∉ univ.image point

theorem padded_list {D : Finset (Fin n)} (m : D.Nonempty) (b : D.card ≤ k) :
    ∃ f : Fin k → Fin n, univ.image f = D := by
  let e := Fintype.equivFinOfCardEq (show Fintype.card ↥D = D.card by simp)
  obtain ⟨a,ha⟩ := m
  let f : Fin k → Fin n := fun j => if t : j.val < D.card then (e.symm ⟨j,t⟩).val else a
  refine ⟨f,?_⟩
  ext y
  constructor
  · intro u
    obtain ⟨z,_,rfl⟩ := mem_image.mp u
    unfold f; split
    · exact Subtype.property _
    exact ha
  intro u
  let v := e ⟨y,u⟩
  exact mem_image.mpr ⟨Fin.castLE b v,mem_univ _,by
    rw [show f (Fin.castLE b v) = (e.symm v).val from dite_eq_left v.isLt]
    simp [v]⟩

abbrev dropSlots (Q l : ℕ) := 1+l*(3*Radius Q+1)

theorem drop_members {X : Type} {G : X → X → Prop} {R j : ℕ} {U V : Finset X}
    {H : PrefixRun G R j U} (p : PathChoice H V) (x : X) :
    p.center ∈ Cleared p ∧ (x ∈ NextSet p ↔ x ∈ V ∧ x ∉ Cleared p) :=
  ⟨mem_insert_self _ _,mem_sdiff⟩

theorem name_deletions {H : PrefixRun E (3*Radius Q) l S} (p : PathChoice H C) :
    Nonempty (CutNames C (NextSet p) (dropSlots Q l)) := by
  have m : (C ∩ Cleared p).Nonempty := ⟨p.center,mem_inter.mpr ⟨p.mem,(drop_members p p.center).1⟩⟩
  obtain ⟨g,e⟩ := padded_list m ((card_le_card inter_subset_right).trans (cleared_bound p))
  refine ⟨g,fun j => (mem_inter.mp (e ▸ mem_image_of_mem g (mem_univ j))).1,?_⟩
  intro x; rw [e,(drop_members p x).2,mem_inter]; tauto

variable {T : Finset (Fin n)}

def blockData (E : Fin n → Fin n → Prop) (d : CutNames C T k) : BlockData n k :=
  ⟨C,T,d.point,fun x y => decide (E x y),
    fun j x y => decide (Within E (· ∈ C) x j y)⟩

def pickGone (d : CutNames C T k) (x : Fin n) : Option (Fin k) :=
  if t : ∃ z, d.point z = x then some t.choose else none

theorem picked_gone (d : CutNames C T k) {x : Fin n} (m : x ∈ C) :
    ((pickGone d x).isNone = true → x ∈ T) ∧ (pickGone d x).elim x d.point = x := by
  unfold pickGone
  split
  next t => exact ⟨by simp,t.choose_spec⟩
  next t =>
    refine ⟨fun _ => (d.residual x).mpr ⟨m,?_⟩,rfl⟩
    intro e; obtain ⟨z,_,u⟩ := mem_image.mp e; exact t ⟨z,u⟩

def asPatch (s : Simple E) (S : Finset (Fin n)) (A : P → Fin n → Prop)
    (d : CutNames C T k) : Patch P k := ⟨layer s S A,(· ∈ C),d.point⟩

variable (s : Simple E) (A : P → Fin n → Prop) (d : CutNames C T k)
    (f : J → Ink P) (a : MarkInput n J)

theorem column_bit (sub : C ⊆ S)
    (old : ∀ j x, x ∈ S → (a j x = true ↔ f j (layer s S A) x))
    (u : Frozen J k Q) (x : Fin n) (m : x ∈ C) :
    frozenBits (blockData E d) a u x = true ↔ freezeColumn f (asPatch s S A d) u x := by
  cases u with
  | old j => exact old j x (sub m)
  | _ => exact decide_eq_true_iff

theorem reply_bits (sub : C ⊆ S)
    (old : ∀ j x, x ∈ S → (a j x = true ↔ f j (layer s S A) x)) :
    frozenReplies f (asPatch s S A d) Q = readReplies (replyBits (blockData E d) a) := by
  funext u z
  exact propext (column_bit s A d f a sub old u _ (d.mem z)).symm

theorem child_layer (S : Finset (Fin n)) (Q : ℕ) :
    residualCanvas f (asPatch s S A d) Q =
      layer s T (freezeColumn f (asPatch s S A d) (Q := Q)) := by
  unfold residualCanvas layer
  congr 1
  funext y
  apply propext
  refine Iff.trans (and_congr Iff.rfl (not_congr ?_)) (d.residual y).symm
  refine (removed_iff _ _).trans ?_
  exact ⟨fun ⟨z,hz⟩ => mem_image.mpr ⟨z,mem_univ _,hz⟩,fun e => by
    obtain ⟨z,_,hz⟩ := mem_image.mp e; exact ⟨z,hz⟩⟩

end
end SparseFO
