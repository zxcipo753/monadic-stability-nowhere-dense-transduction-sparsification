module
public import SparseFO.PagePacking

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (L 0)] [Encodable (L 0)]
    {m : ℕ} (G : SchemeData L) [SchemeWiring G] (c : SymbolIndex L)
    (x : Fin m) (D : InputFamily L m)

def pageCells (m k : ℕ) (s : List Bool) := (portOrder G m k).zip s.reverse

def readSeats (m k : ℕ) (s : List Bool) :=
  packSeats (pageCells G m k s) k

/-- The names written to the file are the original row numbers. All
tests below range over every address including unoccupied ones. -/
def SeatReport [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] (k : ℕ) (f : SeatFile G m) :=
  let t := loadInput c x (sendInput D)
  let H := portHost G c t x
  f.index = k+1 ∧ f.vertices.Nodup ∧
    (∀ i, i ∈ f.vertices ↔ ∃ j : ActiveSeat G c x D, liftSeat j = i) ∧
    (∀ u i b, (u,i,b) ∈ f.colors ↔ ∃ j : ActiveSeat G c x D, liftSeat j = i ∧
      (b = true ↔ H.unary u j)) ∧
    (∀ i j b, (i,j,b) ∈ f.links ↔ ∃ y z : ActiveSeat G c x D, liftSeat y = i ∧
      liftSeat z = j ∧ (b = true ↔ H.binary () y z)) ∧
    ∀ y i, (y,i) ∈ f.designated ↔ liftSeat (portPoint G c t x y) = i

variable [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]

theorem read_seats {k : ℕ} {s : List Bool} (p : PortReport G c x D k s) :
    SeatReport G c x D k (readSeats G m k s) := by
  obtain ⟨v,rfl,full,_,pres,col,link,orig⟩ := p
  let l := pageCells G m k ((portOrder G m k).map v).reverse
  have test (u b) : (u,b) ∈ l ↔ v u = b := by
    simp only [l,pageCells,List.reverse_reverse,paired_bits,full,true_and]
  have atSeat (i) : (seated i l).1 = true ↔ ∃ j : ActiveSeat G c x D, liftSeat j = i := by
    rw [seated_iff,test,pres]
  refine ⟨rfl,(vertex_nodup (B := G.labels) _ (List.nodup_finRange (rowTotal G m))).filter (fun i => (seated i l).1),?_,?_,?_,?_⟩
  · intro i
    exact (pack_vertices l k i).trans ((test _ _).trans (pres i))
  · intro u i b
    change (u,i,b) ∈ l.filterMap (colorRecord l) ↔ _
    rw [color_record,test,atSeat]
    constructor
    · rintro ⟨rfl,j,rfl⟩
      exact ⟨j,rfl,col _ _⟩
    rintro ⟨j,rfl,h⟩
    exact ⟨Bool.eq_iff_iff.mpr ((col _ _).trans h.symm),j,rfl⟩
  · intro i j b
    change (i,j,b) ∈ l.filterMap (linkRecord l) ↔ _
    rw [link_record,test,atSeat,atSeat]
    constructor
    · rintro ⟨rfl,⟨y,rfl⟩,z,rfl⟩
      exact ⟨y,z,rfl,rfl,link _ _⟩
    rintro ⟨y,z,rfl,rfl,h⟩
    exact ⟨Bool.eq_iff_iff.mpr ((link _ _).trans h.symm),⟨y,rfl⟩,z,rfl⟩
  intro y i
  change (y,i) ∈ l.filterMap (pointRecord l) ↔ _
  rw [point_record,test,atSeat]
  constructor
  · rintro ⟨h,j,rfl⟩
    exact congrArg liftSeat ((orig y j).mp h)
  rintro rfl
  exact ⟨(orig y _).mpr rfl,_,rfl⟩

end SparseFO
