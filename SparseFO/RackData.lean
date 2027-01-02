module
public import SparseFO.ShelfKeys
public import SparseFO.PhysicalHandoff
public import SparseFO.PanelTransport

@[expose] public section
open Function Finset
namespace SparseFO

/-- The number, colors and ordered adjacency table of the *physical*
vertices, with one address per real and a separate marker address. -/
structure Rack (T : Type) (m : ℕ) where
  size : ℕ
  marker : Fin size
  point : Fin m → Fin size
  ink : T → Fin size → Bool
  link : Fin size → Fin size → Bool

variable {L : ℕ → Type} {T U Y W : Type} {m n : ℕ}

def Rack.graph (H : Rack T m) : Facts T Unit Empty (Fin H.size) :=
  ⟨fun t y => H.ink t y = true,fun _ y z => H.link y z = true,Empty.elim⟩

abbrev RackFor (S : ℕ → SchemeData L) (m j : ℕ) :=
  Rack (SchemeColors (WithEmpty S j)) m

variable [ShelfKeys L]

def Stamped (S : ℕ → SchemeData L) (D : StructureOn L (Fin m)) (j : ℕ)
    (H : RackFor S m j) :=
  let F := (WithEmpty S j).desc
  Selected S D j ∧ PortMatch H.graph (BuiltHost F D) H.point (LocalPoint F D)
    H.marker Vertex.marker

omit [ShelfKeys L] in
theorem port_read {G : Facts T Unit Empty Y} {F : Facts T Unit Empty W}
    {p : Fin m → Y} {q : Fin m → W} {y : Y} {z : W} {D : StructureOn L (Fin m)}
    {R : GraphReader L T} (h : PortMatch G F p q y z)
    (c : CorrectGraph F R D q) : CorrectGraph G R D p := by
  obtain ⟨e,_,pt,col,adj⟩ := h
  have t {d : ℕ} (u : GraphQuestion T d) (w : Fin d → Y) :=
    facts_transport (G := G) (F := F) e.bijective col (fun _ => adj) u w
  refine ⟨fun a b u => c.1 ((pt a).symm.trans ((congrArg e u).trans (pt b))),?_,?_⟩
  · intro v
    apply (t _ _).trans
    apply (c.2.1 _).trans
    exact exists_congr fun x => by rw [← pt]; exact e.injective.eq_iff
  intro d r v
  apply (t _ _).trans
  rw [← comp_assoc, show e ∘ p = q from funext pt]
  exact c.2.2 _ _ _

variable {S : ℕ → SchemeData L} {j : ℕ} {D : StructureOn L (Fin m)}
    {H : RackFor S m j}

theorem rack_read (h : Stamped S D j H) :
    CorrectGraph H.graph (LocalReader (WithEmpty S j).desc) D H.point := by
  apply port_read h.2
  rcases h.1 with ⟨u,rfl⟩ | ⟨_,i,t,rfl⟩
  · exact empty_read _ D
  exact local_decode _ ((local_ok _ _).mp t.1)

theorem rack_size (h : Stamped S D j H) :
    H.size = Nat.card (SchemeVertex (WithEmpty S j) D) := by
  obtain ⟨e,_⟩ := h.2
  exact (Nat.card_fin _).symm.trans (Nat.card_congr e)

theorem rack_graph {K : Structures L} (mem : K _ D) (h : Stamped S D j H) :
    SubgraphFamily (ScheduledHosts S K) _ (H.graph.binary ()) ∧ Simple (H.graph.binary ()) := by
  obtain ⟨e,_,_,_,edge⟩ := h.2
  have f : ScheduledHosts S K _ ((BuiltHost (WithEmpty S j).desc D).binary ()) :=
    ⟨_,inferInstance,D,j,mem,h.1,rfl⟩
  have s := (direct_simple f).2
  exact ⟨⟨_,_,e.toEmbedding,f,fun _ _ b => (edge _ _).mp b⟩,
    fun _ t => s.1 _ ((edge _ _).mp t),fun _ _ t => (edge _ _).mpr (s.2 _ _ ((edge _ _).mp t))⟩

/-- The first state has just address zero. -/
def markerRack (S : ℕ → SchemeData L) (bits : L 0 → Bool) : RackFor S 0 0 where
  size := 1
  marker := 0
  point := Fin.elim0
  ink t _ := match t with
    | .marker => true
    | .truth z => bits z
    | _ => false
  link _ _ := false

theorem marker_stamp (S : ℕ → SchemeData L) (D : StructureOn L (Fin 0))
    (bits : L 0 → Bool) (h : ∀ z, bits z = true ↔ D 0 z Fin.elim0) :
    Stamped S D 0 (markerRack S bits) := by
  let F := (WithEmpty S 0).desc
  have empty : IsEmpty (QNode F.book D) :=
    ⟨fun x => ((code_onto F.book x).choose F.book.first).elim0⟩
  let e : Fin 1 ≃ SchemeVertex (WithEmpty S 0) D :=
    { toFun := fun _ => .marker
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := by intro v; cases v <;> first | rfl | exact isEmptyElim (by assumption : QNode F.book D) }
  refine ⟨.inl ⟨inferInstance,rfl⟩,e,rfl,fun x => x.elim0,?_,?_⟩
  · intro t x
    cases t <;> first | exact h _ | exact iff_of_true rfl trivial | exact iff_of_false Bool.false_ne_true id
  intro x y
  exact iff_of_false Bool.false_ne_true id

variable (G : SchemeData L) [SchemeWiring G] (x : Fin m) (q : RowBank G m)

/-- Install the directory and its outgoing lists using the port numbering. -/
def rackRows : Rack (SchemeColors G) m :=
  let f := channelHits G x q
  let b := locatedBits f (sourceRow G x)
  let e := portNumber G.labels f.directory.length
  ⟨_,e .marker,e ∘ physicalPoint G x q,fun t i => MarkBit b t (e.symm i),
    fun i j => EdgeBit b (e.symm i) (e.symm j)⟩

omit [ShelfKeys L] in
theorem rack_rows :
    let a := rackRows G x q
    PortMatch a.graph (physicalHost G x q) a.point (physicalPoint G x q)
      a.marker Vertex.marker := by
  let f := channelHits G x q
  let b := locatedBits f (sourceRow G x)
  let e := portNumber G.labels f.directory.length
  exact ⟨e.symm,e.symm_apply_apply _,fun _ => e.symm_apply_apply _,
    fun _ _ => mark_bit b _ _, fun _ _ => edge_bit b _ _⟩

end SparseFO
