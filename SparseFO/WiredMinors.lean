module
public import SparseFO.WiredDescription

@[expose] public section
open Function
namespace SparseFO
variable {L : ℕ → Type} {I A V U B : Type} [DecidableEq I]
  [Fintype I] [Fintype A] [Encodable A] [DecidableEq B]
  {P : SortBook L I A} {F : Description L I A U B}

def wireAgree (h : BookWiring P) (s t : PortLabels B) (i j : V) :
    ExprWiring (PortAgree (P := P) s t i j) := by
  unfold PortAgree
  split
  · split
    · exact fun _ => wireConst (b := True)
    exact wireEqual h i j
  exact fun _ => wireConst (b := False)

def wireContact (d : DescriptionWiring F) (i j : V) (s t : PortLabels B) :
    ExprWiring (PortContact F i j s t) := by
  rcases s with _|(_|⟨_|_,b⟩) <;> rcases t with _|(_|⟨_|_,c⟩)
  all_goals first
    | exact fun _ => wireConst (b := False)
    | exact wireEqual d.book i j
    | exact wireEqual d.book j i
    | exact fun _ => .conj wireConst (.subst (wireLift d.book (d.pairs _) _))

def wireWalk (d : DescriptionWiring F) (t : V → PortLabels B) (i : V) :
    (r : ℕ) → (f : Fin (r+1) → V) → ExprWiring (PortWalk F t i r f)
  | 0,f => wireAgree d.book (t (f 0)) (t i) (f 0) i
  | r+1,f => fun a => .conj
    (.neg (.conj (.neg (wireAgree d.book (t (f 0)) (t (f 1)) (f 0) (f 1) a))
      (.neg (wireContact d (f 1) (f 0) (t (f 1)) (t (f 0)) a))))
    (wireWalk d t i r (f ∘ Fin.succ) a)

def wireTracks (d : DescriptionWiring F) {n r : ℕ} (t : MinorSlot n r → PortLabels B) :
    ExprWiring (PortTracks F t) := fun a =>
  .conj (.allOf fun i => .allOf fun j => .allOf fun b =>
    wireWalk d t (.inl i) r (TrackSlot i j b) a)
    (.conj (.allOf fun _ => .allOf fun _ => .allOf fun _ => .neg
      (wireAgree d.book (B := B) _ _ _ _ a))
      (.allOf fun _ => wireContact d _ _ _ _ a))

def wireMinor [Encodable I] [Fintype B] [Encodable B]
    (d : DescriptionWiring F) (r n : ℕ) : Wiring (HostMinorTest F r n) :=
  .neg (.allOf fun t => wireFor d.book (p := QNot (PortTracks F t))
    (fun a => .neg (wireTracks d t a)))

end SparseFO
