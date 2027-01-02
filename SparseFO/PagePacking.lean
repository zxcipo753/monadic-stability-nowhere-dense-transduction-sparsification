module
public import SparseFO.SeatTracks

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {G : SchemeData L} [SchemeWiring G] {m : ℕ}

def colorRecord (l : List (PageCell G m)) : PageCell G m →
    Option (SchemeColors G × Seat G m × Bool)
  | (.color t i,b) => if (seated i l).1 then some (t,i,b) else none
  | _ => none

def linkRecord (l : List (PageCell G m)) : PageCell G m →
    Option (Seat G m × Seat G m × Bool)
  | (.link i j,b) => if (seated i l).1 && (seated j l).1 then some (i,j,b) else none
  | _ => none

def pointRecord (l : List (PageCell G m)) : PageCell G m →
    Option (Fin m × Seat G m)
  | (.origin y i,b) => if b && (seated i l).1 then some (y,i) else none
  | _ => none

variable (l : List (PageCell G m))

theorem color_record (t : SchemeColors G) (i : Seat G m) (b : Bool) :
    (t,i,b) ∈ l.filterMap (colorRecord l) ↔
    (.color t i,b) ∈ l ∧ (seated i l).1 = true := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨u,v⟩,h,e⟩
    cases u <;> simp [colorRecord] at e
    obtain ⟨s,rfl,rfl,rfl⟩ := e
    exact ⟨h,s⟩
  rintro ⟨h,e⟩
  exact ⟨_,h,by simp [colorRecord,e]⟩

theorem link_record (i j : Seat G m) (b : Bool) :
    (i,j,b) ∈ l.filterMap (linkRecord l) ↔
    (.link i j,b) ∈ l ∧ (seated i l).1 = true ∧ (seated j l).1 = true := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨u,v⟩,h,e⟩
    cases u <;> simp [linkRecord] at e
    obtain ⟨s,rfl,rfl,rfl⟩ := e
    exact ⟨h,s⟩
  rintro ⟨h,e,f⟩
  exact ⟨_,h,by simp [linkRecord,e,f]⟩

theorem point_record (x : Fin m) (i : Seat G m) :
    (x,i) ∈ l.filterMap (pointRecord l) ↔
    (.origin x i,true) ∈ l ∧ (seated i l).1 = true := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨u,v⟩,h,e⟩
    cases u <;> simp [pointRecord] at e
    obtain ⟨⟨rfl,s⟩,rfl,rfl⟩ := e
    exact ⟨h,s⟩
  rintro ⟨h,e⟩
  exact ⟨_,h,by simp [pointRecord,e]⟩

abbrev SeatFile (G : SchemeData L) [SchemeWiring G] (m : ℕ) :=
  GraphFile G.labels (G.tags ⊕ G.marks) (L 0) (RowId G m) m

def packSeats (k : ℕ) : SeatFile G m :=
  let a := allVertices G.labels (List.finRange (rowTotal G m))
  ⟨k+1,a.filter fun i => (seated i l).1,l.filterMap (colorRecord l),
    l.filterMap (linkRecord l),l.filterMap (pointRecord l)⟩

theorem pack_vertices (k : ℕ) (i : Seat G m) :
    i ∈ (packSeats l k).vertices ↔ (.present i,true) ∈ l := by
  simp only [packSeats,List.mem_filter,all_vertices _ List.mem_finRange,true_and,seated_iff]

theorem paired_bits {α : Type} (f : α → Bool) (v : List α) (i : α) (b : Bool) :
    (i,b) ∈ v.zip (v.map f) ↔ i ∈ v ∧ f i = b := by
  induction v with
  | nil => simp
  | cons j v ih =>
    simp only [List.map_cons,List.zip_cons_cons,List.mem_cons,Prod.mk.injEq,ih]
    grind

end SparseFO
