module
public import SparseFO.PortExpressions

@[expose] public section
open Function
namespace SparseFO
variable {L : ℕ → Type} {I A U B X V : Type} [DecidableEq I] [Finite A]
    [DecidableEq B] {D : StructureOn L X} (F : Description L I A U B) {r n : ℕ}

def PortTracks (t : MinorSlot n r → PortLabels B) : QExpr F.book (MinorSlot n r) :=
  let eq := fun i j => PortAgree (P := F.book) (t i) (t j) i j
  let edge := fun i j => PortContact F i j (t i) (t j)
  QAnd (QAll fun i => QAll fun j => QAll fun b =>
    PortWalk F t (.inl i) r (TrackSlot i j b))
    (QAnd (QAll fun d : Different n => QAll fun u => QAll fun v =>
      QNot (eq (.inr (d.val.1,u)) (.inr (d.val.2,v))))
      (QAll fun d : Different n => edge
        (TrackSlot d.val.1 d.val.2 false 0) (TrackSlot d.val.2 d.val.1 true 0)))

theorem port_tracks (t : MinorSlot n r → PortLabels B) (v : MinorSlot n r → QNode F.book D) :
    (PortTracks F t).run D v ↔ MinorWitness (Edge (LocalFacts F D)) r n (PortAssignment F t v) := by
  refine and_congr (forall_congr' fun i => forall_congr' fun j => forall_congr' fun b =>
    port_walk F t (.inl i) (TrackSlot i j b) v) (and_congr ?_ ?_)
  · constructor
    · exact fun h i j ne u w e => h ⟨(i,j),ne⟩ u w (by
        exact (port_agree _ _ _ _ v).mpr e)
    exact fun g d u w e => g _ _ d.property u w ((port_agree _ _ _ _ v).mp e)
  constructor
  · intro h i j ne
    exact (port_contact F _ _ _ _ v).mp (h ⟨(i,j),ne⟩)
  exact fun h d => (port_contact F _ _ _ _ v).mpr (h _ _ d.property)

variable [Finite I] [Finite B]

def HostMinorTest (r n : ℕ) : Bare L Empty :=
  .neg (.allOf fun t : MinorSlot n r → PortLabels B => QFor (QNot (PortTracks F t)))

theorem host_minor_test [Nonempty X] (D : StructureOn L X) (r n : ℕ) :
    Interp D (HostMinorTest F r n) Empty.elim ↔ CliqueMinor ((BuiltHost F D).binary ()) r n := by
  rw [minor_witness]
  change (¬ ∀ t : MinorSlot n r → PortLabels B, Interp D (QFor (QNot (PortTracks F t))) Empty.elim) ↔ _
  simp only [q_for,not_forall]
  constructor
  · rintro ⟨t,v,h⟩
    exact ⟨_,(port_tracks F t v).mp (not_not.mp h)⟩
  rintro ⟨w,h⟩
  let d := QReal F.book D (Classical.ofNonempty : X)
  let t := PortOf ∘ w
  let v := ForgetPort d ∘ w
  have e : PortAssignment F t v = w := funext fun i => port_vertex d (w i)
  refine ⟨t,v,fun g => g ((port_tracks F t v).mpr ?_)⟩
  rw [e]
  exact h

variable [Finite U] [Finite (PositiveSymbols L)]

def BadOrder (r n : ℕ) : Bare L Empty := .conj (LocalOK F) (HostMinorTest F r n)

theorem exclusion_sentence (h : LadderBook L) (r : ℕ) :
    ∃ n, 2 ≤ n ∧ ∀ X D, Gamma h X D → ¬ Interp D (BadOrder F r n) Empty.elim := by
  obtain ⟨n,sz,ban⟩ := passing_sparse F h r
  refine ⟨n,sz,?_⟩
  intro X D g bad
  let _ := g.1
  exact ban X D g bad.1 ((host_minor_test F D r n).mp bad.2)

end SparseFO
