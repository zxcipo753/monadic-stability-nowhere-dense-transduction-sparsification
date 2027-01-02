module
public import SparseFO.PhysicalOutput

@[expose] public section
open Function Finset
namespace SparseFO
variable {d m : ℕ} {T : RowTests d} {U B N : Type}
    (f : HitFiles d U B N) (x : Fin d) (h : HitOrder T f.directory)

theorem source_index (i : SlotId f) : sourceIndex f x i = (keptAt h i).val := by
  have b : readHit f.directory i < d := (keptAt h i).val.isLt
  rw [sourceIndex,dite_eq_left b]
  rfl

theorem hit_point (p : Fin m → Fin d) (u : Fin m) (v : FirstRow T (p u) = true) :
    MapPorts (keptAt h) (hitPoint f p u) = Vertex.base ⟨p u,v⟩ := by
  have a := locate_hit h ⟨p u,v⟩
  have b : f.directory.idxOf (p u).val < f.directory.length := (locateHit h ⟨p u,v⟩).isLt
  rw [hitPoint,dite_eq_left b]
  exact congrArg Vertex.base a

def originalBits (T : RowTests d) : BitTables U B N (KeptRow T) where
  marks u i := f.colors u i
  edge b i j := decide (j.val.val ∈ f.outgoing b i)
  truth := f.truth

include h in
theorem hit_match (p : Fin m → Fin d) (v : ∀ u, FirstRow T (p u) = true) :
    PortMatch (GraphHost (ReadBits (locatedBits f x))) (GraphHost (ReadBits (originalBits f T)))
      (hitPoint f p) (fun u => Vertex.base ⟨p u,v u⟩) Vertex.marker Vertex.marker := by
  let a := MapPorts (B := B) (keptAt h)
  have e : Bijective a := ⟨lift_inj (kept_injective h),lift_onto (hitEquiv h).surjective⟩
  refine ⟨Equiv.ofBijective a e,rfl,fun u => hit_point f h p u (v u),?_,?_⟩
  · apply lift_colors (f := keptAt h)
    · intro u i
      simp only [ReadBits,locatedBits,originalBits,port_vector,source_index f x h]
    exact fun _ => Iff.rfl
  apply lift_edge (kept_injective h)
  intro b i j
  simp only [ReadBits,locatedBits,originalBits,sourceLists,port_vector,source_index f x h]
  rfl

theorem compose_ports {A C D W Y : Type} {G : Facts A Unit Empty C} {H : Facts A Unit Empty D}
    {R : Facts A Unit Empty W} {p : Y → C} {q : Y → D} {z : Y → W} {a : C} {b : D} {r : W}
    (u : PortMatch G H p q a b) (v : PortMatch H R q z b r) :
    PortMatch G R p z a r := by
  obtain ⟨e,g,t,m,w⟩ := u
  obtain ⟨e',g',t',m',w'⟩ := v
  exact ⟨e.trans e',(congrArg e' g).trans g',fun i => (congrArg e' (t i)).trans (t' i),
    fun l i => (m l i).trans (m' l _),fun i j => (w i j).trans (w' _ _)⟩

end SparseFO
