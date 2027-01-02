module
public import SparseFO.ZLoadCost

@[expose] public section
open Function Finset Encodable
namespace SparseFO
variable {n m : ℕ}

def compactRows (T : RowTests n) : List (KeptRow T) :=
  ((List.finRange n).filter (FirstRow T)).attachWith _ (fun _ h => (List.mem_filter.mp h).2)

theorem directory_rows (T : RowTests n) : (compactRows T).Nodup ∧
    (∀ v, v ∈ compactRows T) ∧ (compactRows T).length ≤ n := by
  unfold compactRows
  refine ⟨List.Nodup.of_map Subtype.val ?_,?_,?_⟩
  · rw [List.attachWith_map_subtype_val]; exact (List.nodup_finRange _).filter _
  · intro v; rw [List.mem_attachWith]; exact List.mem_filter.mpr ⟨List.mem_finRange _,v.property⟩
  rw [List.length_attachWith]
  exact (List.length_filter_le _ _).trans (by simp)

variable {U B N Y : Type} [Fintype B] [Encodable B]

def allPorts (B : Type) [Fintype B] [Encodable B] (a : Y) : List (Vertex B Y) :=
  .base a :: (List.ofFn fun i => Vertex.left (fintypeEquivFin.symm i) a) ++
    (List.ofFn fun i => Vertex.right (fintypeEquivFin.symm i) a)

def allVertices (B : Type) [Fintype B] [Encodable B] (l : List Y) : List (Vertex B Y) :=
  .marker :: l.flatMap (allPorts B)

theorem all_vertices (l : List Y) (h : ∀ y, y ∈ l) (v : Vertex B Y) : v ∈ allVertices B l := by
  cases v with
  | marker => exact List.mem_cons_self
  | base y => exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨y,h _,by simp [allPorts]⟩)
  | left b y | right b y =>
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨y,h _,?_⟩
    simp [allPorts,List.mem_ofFn]
    exact ⟨_,fintypeEquivFin.symm_apply_apply b⟩

theorem vertex_count (l : List Y) :
    (allVertices B l).length ≤ l.length*(1+2*Fintype.card B)+1 := by
  rw [allVertices,List.length_cons,List.length_flatMap]
  refine Nat.succ_le_succ (list_ceiling _ _ _ fun y => ?_)
  simp only [allPorts,List.length_cons,List.length_append,List.length_ofFn]; omega

theorem port_nodup (y : Y) : (allPorts B y).Nodup := by
  simp only [allPorts,List.nodup_append,List.nodup_cons,List.nodup_ofFn,List.mem_ofFn]
  simp [Injective]

theorem vertex_nodup (l : List Y) (h : l.Nodup) : (allVertices B l).Nodup := by
  rw [allVertices,List.nodup_cons,List.nodup_flatMap]
  refine ⟨by simp [List.mem_flatMap,allPorts,List.mem_ofFn],fun _ _ => port_nodup _,?_⟩
  apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp h)
  intro x y ne
  apply List.disjoint_left.mpr
  intro v
  cases v <;> simp [allPorts,List.mem_ofFn] <;> grind

/-- A directory records both endpoints of each bit. Vertex names are a
port symbol and the original row counter, not a quotient operation. -/
structure GraphFile (B U N Y : Type) (m : ℕ) where
  index : ℕ
  vertices : List (Vertex B Y)
  colors : List (Tag U B N × Vertex B Y × Bool)
  links : List (Vertex B Y × Vertex B Y × Bool)
  designated : List (Fin m × Vertex B Y)

variable [DecidableEq Y] [DecidableEq B] (T : BitTables U B N Y) (k : ℕ) (l : List Y)
    (tags : List (Tag U B N)) (point : Fin m → Vertex B Y)

def writeFile : GraphFile B U N Y m :=
  let v := allVertices B l
  ⟨k,v,tags.flatMap fun t => v.map fun i => (t,i,MarkBit T t i),
    v.flatMap fun i => v.map fun j => (i,j,EdgeBit T i j),List.ofFn fun x => (x,point x)⟩

def ExactFile (G : Facts (Tag U B N) Unit Empty (Vertex B Y)) (k : ℕ)
    (point : Fin m → Vertex B Y) (f : GraphFile B U N Y m) :=
  f.index = k ∧ f.vertices.Nodup ∧ (∀ y, y ∈ f.vertices) ∧
  (∀ u y, (u,y,true) ∈ f.colors ↔ G.unary u y) ∧
  (∀ y z, (y,z,true) ∈ f.links ↔ G.binary () y z) ∧
  ∀ x y, (x,y) ∈ f.designated ↔ point x = y

theorem write_file (h : l.Nodup) (all : ∀ y, y ∈ l) (full : ∀ u, u ∈ tags) :
    ExactFile (GraphHost (ReadBits T)) k point (writeFile T k l tags point) := by
  refine ⟨rfl,vertex_nodup _ h,all_vertices _ all,?_,?_,?_⟩
  · intro u y
    simp [writeFile,List.mem_flatMap,full,all_vertices _ all,mark_bit,GraphHost]
  · intro y z
    simp [writeFile,List.mem_flatMap,all_vertices _ all,edge_bit,GraphHost]
  intro x y
  simp [writeFile,List.mem_ofFn]

end SparseFO
