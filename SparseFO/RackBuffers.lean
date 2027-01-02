module
public import SparseFO.RackViews

@[expose] public section
open Function Finset
namespace SparseFO

variable {I A : Type} [Fintype I] [DecidableEq I] {L : ℕ → Type} {m n s : ℕ} {P U : Type}

/-- Store one result for each element of a finite indexing type.
The choice of enumeration is erased by the inverse lookup. -/
def tabBy (f : I → A) (e : I ≃ Fin (Fintype.card I)) : I → A :=
  let a := portVector (f ∘ e.symm)
  a ∘ e

omit [DecidableEq I] in
theorem tab_by (f : I → A) (e : I ≃ Fin (Fintype.card I)) : tabBy f e = f := by
  funext i
  simp [tabBy,port_vector]

def tabOnce (f : I → A) :=
  (Fintype.truncEquivFin I).lift (tabBy f)
    (fun e g => (tab_by f e).trans (tab_by f g).symm)

theorem tab_once (f : I → A) : tabOnce f = f := by
  unfold tabOnce
  generalize Fintype.truncEquivFin I = o
  induction o using Trunc.ind with
  | _ e => exact tab_by f e

def recoverCell {B : I → Type} (a : I → Σ i, B i) (h : ∀ i, (a i).1 = i) (i : I) :
    B i := h i ▸ (a i).2

def tabDependent {B : I → Type} (f : ∀ i, B i) : ∀ i, B i :=
  let g (i : I) : Σ j, B j := ⟨i,f i⟩
  let a := tabOnce g
  recoverCell a (by intro i; rw [show a = g from tab_once _])

theorem tab_dependent {B : I → Type} (f : ∀ i, B i) : tabDependent f = f := by
  let g (i : I) : Σ j, B j := ⟨i,f i⟩
  have a (t : I → Σ j, B j) (e : t = g) (h : ∀ i, (t i).1 = i) : recoverCell t h = f := by
    subst t; rfl
  exact a (tabOnce g) (tab_once g) _

def bufferRack (H : Rack U m) [Fintype U] [DecidableEq U] : Rack U m :=
  ⟨H.size,H.marker,portVector H.point,tabOnce (fun u => portVector (H.ink u)),
    portVector (fun i => portVector (H.link i))⟩

theorem buffer_rack (H : Rack U m) [Fintype U] [DecidableEq U] : bufferRack H = H := by
  simp only [bufferRack,port_vector,tab_once]

/-- Build the graph page when installing the query. The closure for
subsequent assignments only supplies the mark store. -/
def bindPage (x : RackView U m n) (h : Simple x.adj) (f : P ≃ Fin s)
    (p : GraphQuestion P 0) : MarkInput n P → Bool :=
  (binderFiles (observedCode n x.edges p).1).lift (fun o =>
    let tape := (readyOutput n x.edges f p o).map relocate
    fun b => answerAt (answerRow tape (storeMarks f b)) (Fin.elim0 : Fin 0 → Fin n))
    (by
      intro a v
      funext b
      have e : ShowsGraph x.edges x.adj := fun _ _ => Iff.rfl
      exact Bool.eq_iff_iff.mpr ((ready_output e h f p (by decide) a b Fin.elim0).trans
        (ready_output e h f p (by decide) v b Fin.elim0).symm))

theorem bind_page (x : RackView U m n) (h : Simple x.adj) (f : P ≃ Fin s)
    (p : GraphQuestion P 0) : bindPage x h f p = useView x h f p := by
  funext b
  apply Bool.eq_iff_iff.mpr
  have e : ShowsGraph x.edges x.adj := fun _ _ => Iff.rfl
  apply Iff.trans _ (issued_answers e h f p (by decide) b Fin.elim0).symm
  unfold bindPage
  generalize binderFiles (observedCode n x.edges p).1 = z
  induction z using Trunc.ind with
  | _ a => exact ready_output e h f p (by decide) a b Fin.elim0

variable [ShelfKeys L]
local instance : DecidableEq (SymbolSet L) := Encodable.decidableEqOfEncodable _

def normalizedPages (D : InputFamily L m) :=
  tabDependent (B := fun r : SymbolSet L => (Fin r.1 → Fin m) → Bool) fun r =>
    normalizeTable (D r)

def bufferedSlices (D : InputFamily L (m+1)) : SliceBits L m :=
  let a := normalizedPages D
  fun n r v => a ⟨n,r⟩ ((finSuccEquiv m).symm ∘ v)

theorem buffered_slices (D : InputFamily L (m+1)) : bufferedSlices D = nextBits D := by
  simp only [bufferedSlices,normalizedPages,tab_dependent]
  rfl

def bufferedDrop (D : InputFamily L (m+1)) : InputFamily L m :=
  let a := normalizedPages D
  tabDependent (B := fun r : SymbolSet L => RelationData m r.1) fun r =>
    .dense (portVector fun i => a r (Fin.succ ∘ (lexSlots m r.1).symm i))

theorem buffered_drop (D : InputFamily L (m+1)) : bufferedDrop D = dropFirst D := by
  simp only [bufferedDrop,normalizedPages,tab_dependent]
  rfl

end SparseFO
