module
public import SparseFO.MarkBlocks

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {P J : Type} {Q k i l h : ℕ} {F : GTest P} {f : J → Ink P}
    (A : QueryBank f F Q k i) (b : MarkBoard Q l h)
    {S C : Finset (Fin b.n)} (d : CutNames C b.S k)
    {p : ChildPrograms b.n Q k J} (a : MarkInput b.n J)
    (u : P → Fin b.n → Prop)

theorem mark_return (run : BankRun A b p) (sub : C ⊆ S)
    (old : ∀ j x, x ∈ S → (a j x = true ↔ f j (layer b.simple S u) x))
    (x : Fin b.n) (m : x ∈ C) :
    let D := blockData b.E d
    let z := pickGone d x
    runMarks (p z (replyBits D a)) (frozenBits D a) x = true ↔
      F (layer b.simple S u) (· ∈ C) (fun _ => x) := by
  let B := asPatch b.simple S u d
  let D := blockData b.E d
  let z := pickGone d x
  let r := replyBits (Q := Q) D a
  have read : readsOn b (frozenBits D a) (freezeColumn f B (Q := Q)) :=
    fun j y g => column_bit b.simple u d f a sub old j y ((d.residual y).mp g).1
  have eq : frozenReplies f B Q = readReplies r := reply_bits b.simple u d f a sub old
  have y := (run z r).2 _ _ read x (picked_gone d m).1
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
  have back : z.elim x d.point = x := (picked_gone d m).2
  exact y.trans (e.trans (iff_of_eq (congrArg
    (fun v : Fin b.n => F (layer b.simple S u) (· ∈ C) (fun _ => v)) back)))

theorem routed_cover {n : ℕ} {E : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    (Spos : S.Nonempty) (L : Layout E (Radius Q) S) :
    ∃ route : Fin n → BlockId L, ∀ x ∈ S, ∀ y,
      Within E (· ∈ S) x (Radius Q) y → y ∈ ClusterPiece L (route x) := by
  choose v t using layout_covers L
  obtain ⟨w,m⟩ := Spos
  refine ⟨fun x => if a : x ∈ S then v ⟨x,a⟩ else v ⟨w,m⟩,fun x a y g => ?_⟩
  simp only [dite_eq_left a]
  exact t ⟨x,a⟩ y g

theorem local_return {n : ℕ} {E : Fin n → Fin n → Prop} {S C : Finset (Fin n)}
    (s : Simple E) (u : P → Fin n → Prop) (loc : LocalAt Q {i} F)
    (sub : C ⊆ S) {x : Fin n} (g : x ∈ S)
    (cover : ∀ y, Within E (· ∈ S) x (Radius Q) y → y ∈ C) :
    x ∈ C ∧ (F (layer s S u) (· ∈ C) (fun _ => x) ↔ Full F (layer s S u) (fun _ => x)) :=
  ⟨cover x (within_longer (r := 0) ⟨g,rfl⟩ (Nat.zero_le _)),
    loc.fixed (layer s S u) (fun _ => x) (fun _ _ => g) (· ∈ C)
      (fun _ m => sub m) (fun _ _ => cover)⟩

end
end SparseFO
