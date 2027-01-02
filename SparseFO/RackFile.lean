module
public import SparseFO.RackEndToEnd

@[expose] public section
open Function Finset
namespace SparseFO

variable {B U N Y : Type} {m n : ℕ}

/-- Every directory entry, all colors, both orientations of the
adjacency table, the real addresses, and the tag field. -/
def fileEntries (D : GraphFile B U N Y m) :=
  D.vertices.length + D.colors.length + D.links.length + D.designated.length + 1

theorem list_census {A : Type} [Fintype A] (l : List A) (h : l.Nodup) (u : ∀ a, a ∈ l) :
    l.length = Fintype.card A := by
  classical
  have e : l.toFinset = univ := by ext; simp [u]
  rw [← List.toFinset_card_of_nodup h,e,card_univ]

theorem entry_number [Fintype Y] [DecidableEq Y] [Fintype B] [Encodable B] [DecidableEq B]
    (T : BitTables U B N Y) (i : ℕ) (l : List Y) (tags : List (Tag U B N))
    (point : Fin m → Vertex B Y) (h : l.Nodup) (u : ∀ x, x ∈ l) :
    let v := Fintype.card (Vertex B Y)
    fileEntries (writeFile T i l tags point) = v + tags.length*v + v*v + m + 1 := by
  intro v
  have le : (allVertices B l).length = v := list_census _ (vertex_nodup _ h) (all_vertices _ u)
  simp [fileEntries,writeFile,List.length_flatMap,le]

theorem file_allowance {m v l t : ℕ} (a : m ≤ t) (b : v ≤ t) (c : v*v ≤ t) :
    t + (v+l*v+v*v+m+1) ≤ (l+8)*(t+1) := by
  have := Nat.mul_le_mul_left l b
  nlinarith

variable {L : ℕ → Type} [ShelfKeys L] (F : SchemeData L) [SchemeWiring F]
    (x : Fin m) (q : RowBank F m)

theorem routed_writes (i : ℕ) :
    addressVisits F x q + fileEntries (routedFile F x q i) ≤
      ((labelList F).length + 8)*(addressVisits F x q+1) := by
  unfold routedFile outputHits
  rw [entry_number _ _ _ _ _ (List.nodup_finRange _) (List.mem_finRange)]
  let f := channelHits F x q
  let v := Fintype.card (Vertex F.labels (SlotId f))
  apply file_allowance
  · have h := Nat.le_mul_of_pos_right m (show 0 < f.directory.length+1 by omega)
    change m ≤ m*(f.directory.length+1)+v*(m+1)+v*v+_
    omega
  · have h := Nat.le_mul_of_pos_right v (show 0 < m+1 by omega)
    change v ≤ m*(f.directory.length+1)+v*(m+1)+v*v+_
    omega
  change v*v ≤ m*(f.directory.length+1)+v*(m+1)+v*v+_
  omega

variable {T W : Type} [Fintype U] [Encodable U] {k : ℕ}
    (a : Fits L (k+1)) (R : GraphReader L T) (S : GraphReader (StepSymbol L T) U)
    (v : Fin n ≃ W) (G : Facts U Unit Empty W) (z : Fin (m+1) → W)

variable [PagePlan]

theorem fired_file {r : RackOutput a (m+1)} {t : ℕ} (run : Fired a R S v G z r t) :
    ∃ i d, let A := UniversalSchedule a i
           let rows := paidRows A (issueBank a R S v G z i)
           let file := routedFile A 0 rows i
           GuardRun (issueTest a R S v G z) 0 d i ∧
           r = issueResult a R S v G z i ∧
           ExactFile (physicalHost A 0 rows) (i+1) (physicalPoint A 0 rows) file ∧
           issueBase a R S v G z i d + (addressVisits A 0 rows + fileEntries file) ≤ t := by
  obtain ⟨i,d,f,rfl,rfl⟩ := run
  exact ⟨i,d,f,rfl,routed_file _ _ _ _,Nat.add_le_add_left (routed_writes _ _ _ _) _⟩

end SparseFO
