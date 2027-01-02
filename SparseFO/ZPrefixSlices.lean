module
public import SparseFO.ZContracts
public import SparseFO.OutputGrowth

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {X Y T : Type} {n : ℕ}

/-- All occurrences of the fresh point are recorded, without selecting
a distinguished one. The remaining coordinates retain their positions. -/
def freshMask (v : Fin n → Option X) := univ.filter fun i => (v i).isNone

abbrev OldPosition {n : ℕ} (J : Finset (Fin n)) := {i // i ∉ J}

def oldPayload (v : Fin n → Option X) (i : OldPosition (freshMask v)) : X :=
  (v i).get (by have h := i.property; simp [freshMask] at h; exact Option.isSome_iff_ne_none.mpr h)

def spliceTuple (J : Finset (Fin n)) (w : OldPosition J → X) (i : Fin n) :=
  if h : i ∈ J then none else some (w ⟨i,h⟩)

theorem splice_tuple (v : Fin n → Option X) : spliceTuple (freshMask v) (oldPayload v) = v := by
  funext i
  rw [spliceTuple]
  split
  next h => symm; simpa [freshMask] using h
  exact Option.some_get _

theorem payload_arity {v : Fin n → Option X} (h : (freshMask v).Nonempty) :
    Fintype.card (OldPosition (freshMask v)) < n := by
  obtain ⟨j,t⟩ := h
  have lt := Fintype.card_lt_of_injective_not_surjective
    (Subtype.val : OldPosition (freshMask v) → Fin n) Subtype.val_injective (fun sur => by
      obtain ⟨i,e⟩ := sur j; exact i.property (e.symm ▸ t))
  simpa using lt

def prefixReduct (D : StructureOn L (Option X)) : StructureOn L X :=
  fun k r v => D k r (some ∘ v)

def insertSlice (D : StructureOn L (Option X)) (p : X → Y) (r : L n)
    (J : Finset (Fin n)) (v : OldPosition J → Y) :=
  ∃ w, p ∘ w = v ∧ D n r (spliceTuple J w)

def nextRead (H : Facts T Unit Empty Y) (R : GraphReader L T)
    (s : ∀ J : Finset (Fin n), (OldPosition J → Y) → Prop) (r : L n) (v : Fin n → Option Y) :=
  if h : freshMask v = ∅ then
    Sat H (R.read n r) (fun i => oldPayload v ⟨i,by simp [h]⟩)
  else s (freshMask v) (oldPayload v)

theorem fresh_map (p : X → Y) (v : Fin n → Option X) :
    freshMask (Option.map p ∘ v) = freshMask v := by
  ext i; simp [freshMask]

theorem slice_read (D : StructureOn L (Option X)) (p : X → Y) (H : Facts T Unit Empty Y)
    (R : GraphReader L T) (ok : CorrectGraph H R (prefixReduct D) p)
    (r : L n) (v : Fin n → Option X) :
    nextRead H R (insertSlice D p r) r (Option.map p ∘ v) ↔ D n r v := by
  let u := Option.map p ∘ v
  have e : freshMask u = freshMask v := fresh_map _ _
  let w : OldPosition (freshMask u) → X := fun i => oldPayload v ⟨i.val,by rw [← e]; exact i.property⟩
  have a : p ∘ w = oldPayload u := by
    funext i
    apply Option.some.inj
    rw [show some (oldPayload u i) = u i from Option.some_get _]
    change some (p (w i)) = Option.map p (v i)
    exact congrArg (Option.map p) (show some (w i) = v i from Option.some_get _)
  have b : spliceTuple (freshMask u) w = v := by
    funext i; rw [spliceTuple]; split
    next h => rw [e] at h; symm; simpa [freshMask] using h
    exact Option.some_get _
  unfold nextRead
  split
  next h =>
    change freshMask u = ∅ at h
    let f : Fin n → X := fun i => w ⟨i,by simp [h]⟩
    have z : some ∘ f = v := funext fun _ => Option.some_get _
    have g : (fun i => oldPayload u ⟨i,by simp [h]⟩) = p ∘ f := funext fun _ => (congrFun a _).symm
    exact (iff_of_eq (congrArg (Sat H (R.read n r)) g)).trans
      ((ok.2.2 n r f).trans (iff_of_eq (congrArg (D n r) z)))
  constructor
  · rintro ⟨f,h,t⟩
    have eq : f = w := funext fun i => ok.1 (congrFun (h.trans a.symm) i)
    subst f; exact b ▸ t
  exact fun t => ⟨w,a,b.symm ▸ t⟩

end SparseFO
