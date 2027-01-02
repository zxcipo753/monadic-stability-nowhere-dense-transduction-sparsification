module
public import SparseFO.OrderedRouting
public import SparseFO.RankedBoard

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {P J : Type} {Q k i l h : ℕ} {F : GTest P} {f : J → Ink P}
    (A : QueryBank f F Q k i) (b : RankBoard Q l h)
    {S C : Finset (Fin b.n)} (d : CutNames C b.S k)
    {p : ChildPrograms b.n Q k J} (a : MarkInput b.n J)
    (u : P → Fin b.n → Prop)

theorem sorted_return (run : RankBank A b p) (sub : C ⊆ S)
    (old : ∀ j x, x ∈ S → (a j x = true ↔ f j (layer b.simple S u) x))
    (x : Fin b.n) (m : x ∈ C) :
    let D := blockData b.E d
    let z := firstGone d x
    runMarks (p z (replyBits D a)) (frozenBits D a) x = true ↔
      F (layer b.simple S u) (· ∈ C) (fun _ => x) := by
  let B := asPatch b.simple S u d
  let D := blockData b.E d
  let z := firstGone d x
  let r := replyBits (Q := Q) D a
  have read : rankReads b (frozenBits D a) (freezeColumn f B (Q := Q)) :=
    fun j y g => column_bit b.simple u d f a sub old j y ((d.residual y).mp g).1
  have eq : frozenReplies f B Q = readReplies r := reply_bits b.simple u d f a sub old
  have y := (run z r).2 _ _ read x (first_gone d m).1
  have e : Full (A.ask z r) (layer b.simple b.S (freezeColumn f B (Q := Q))) (fun _ => x) ↔
      F (layer b.simple S u) (· ∈ C) (fun _ => z.elim x d.point) := by
    have live : (fun y : Fin b.n => y ∈ b.S) = fun y => B.part y ∧ y ∉ removedSet B := by
      funext y
      apply propext
      refine (d.residual y).trans (and_congr Iff.rfl (not_congr ?_))
      exact Iff.trans (show y ∈ univ.image d.point ↔ ∃ j, d.point j = y by simp)
        (removed_iff B y).symm
    exact Iff.trans (iff_of_eq (congrArg (fun L : Fin b.n → Prop =>
      Full (A.ask z r) ⟨Fin b.n,b.E,b.simple,L,freezeColumn f B⟩ (fun _ => x)) live))
      (A.answers z r B eq x)
  have back : z.elim x d.point = x := (first_gone d m).2
  exact y.trans (e.trans (iff_of_eq (congrArg
    (fun v : Fin b.n => F (layer b.simple S u) (· ∈ C) (fun _ => v)) back)))

end
end SparseFO
