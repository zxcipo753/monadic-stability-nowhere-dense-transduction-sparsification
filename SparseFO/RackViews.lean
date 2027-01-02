module
public import SparseFO.RackEvaluation
public import SparseFO.StaticPalette

@[expose] public section
open Function Finset
namespace SparseFO

variable {m n b : ℕ} {P U W : Type}

/-- These are the only data supplied by a graph producer to the
question machine. The edge store, color array and real addresses are
ordinary finite data. -/
structure RackView (U : Type) (m n : ℕ) where
  edges : BitStore
  colors : MarkInput n U
  positions : Fin m → Fin n

def ViewOf (x : RackView U m n) (v : Fin n ≃ W) (G : Facts U Unit Empty W) (z : Fin m → W) :=
  ShowsGraph x.edges (indexedEdge v G) ∧ x.colors = indexedMarks v G ∧
  x.positions = v.symm ∘ z ∧ Simple (G.binary ())

def RackView.adj (x : RackView U m n) (i j : Fin n) :=
  readStore x.edges i.val j.val = true

theorem view_simple {x : RackView U m n} {v : Fin n ≃ W} {G : Facts U Unit Empty W}
    {z : Fin m → W} (h : ViewOf x v G z) : Simple x.adj := by
  obtain ⟨e,_,_,s⟩ := h
  exact ⟨fun _ u => s.1 _ ((e _ _).mp u),fun _ _ u => (e _ _).mpr (s.2 _ _ ((e _ _).mp u))⟩

def useView (x : RackView U m n) (s : Simple x.adj) (f : P ≃ Fin b)
    (p : GraphQuestion P 0) (a : MarkInput n P) :=
  issuedAnswers (g := x.edges) (fun _ _ => Iff.rfl) s f p (by decide) a Fin.elim0

variable [PagePlan]

theorem use_view (x : RackView U m n) (s : Simple x.adj) {v : Fin n ≃ W}
    {G : Facts U Unit Empty W} {z : Fin m → W} (h : ViewOf x v G z) (f : P ≃ Fin b)
    (p : GraphQuestion P 0) (a : MarkInput n P) :
    useView x s f p a =
      answerAt (measuredAnswer ((readyOutput n (mountBits v G) f p
        (tabOrder n (mountBits v G) p)).map relocate) (storeMarks f a)).2
        (Fin.elim0 : Fin 0 → Fin n) := by
  have simpE : Simple (indexedEdge v G) := ⟨fun _ => h.2.2.2.1 _,fun _ _ => h.2.2.2.2 _ _⟩
  have eq : x.adj = indexedEdge v G := funext fun i => funext fun j => propext (h.1 i j)
  have t := issued_answers (g := x.edges) (fun _ _ => Iff.rfl) s f p (by decide) a Fin.elim0
  change useView x s f p a = true ↔ Sat (assignment x.adj a) p Fin.elim0 at t
  rw [eq] at t
  apply Bool.eq_iff_iff.mpr
  rw [(answer_execution _ _).2.1,← answer_row]
  exact t.trans (ready_output (mount_bits v G) simpE f p (by decide) _ _ _).symm

def returnedView {l : ℕ} (H : Rack U l) (z : Fin m → Fin H.size) :
    RackView U m H.size :=
  ⟨storeMarks (Equiv.refl _) H.link,H.ink,z⟩

omit [PagePlan] in
theorem returned_view {l : ℕ} (H : Rack U l) (z : Fin m → Fin H.size)
    (s : Simple (H.graph.binary ())) :
    ViewOf (returnedView H z) (Equiv.refl _) H.graph z := by
  refine ⟨?_,?_,rfl,s⟩
  · intro i j
    simp [returnedView,storeMarks,readStore,rowRead,indexedEdge,Rack.graph]
  classical
  funext t i
  apply Bool.eq_iff_iff.mpr
  rw [indexedMarks,decide_eq_true_eq]
  rfl

variable {L : ℕ → Type} {T : Type}
def initialView (D : InputFamily L (m+1)) (H : Rack T m) :
    RackView (SmallTags L T) (m+1) (H.size+1) :=
  let v := finSuccEquiv H.size
  let back := findSources H.point (Equiv.refl _)
  ⟨edgeBits v H.link,staticMarks v (nextBits D) back H.ink H.link,
    v.symm ∘ (id ∘ Option.map H.point ∘ finSuccEquiv m)⟩

omit [PagePlan] in
theorem initial_view (D : InputFamily L (m+1)) (H : Rack T m) (inj : Injective H.point)
    (s : Simple (H.graph.binary ())) :
    ViewOf (initialView D H) (finSuccEquiv _) (basePanel D H)
      (id ∘ Option.map H.point ∘ finSuccEquiv m) := by
  rw [base_panel D H inj]
  exact ⟨edge_bits _ (G := H.graph) _ (fun _ _ => Iff.rfl),
    static_marks _ _ _ (next_bits D) H.graph H.point _ (find_sources inj (Equiv.refl _))
      _ _ (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl),rfl,isolate_simple s⟩

end SparseFO
