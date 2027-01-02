module
public import SparseFO.MatrixBijection

@[expose] public section
open Function Finset
namespace SparseFO
variable {d : ℕ} {T : RowTests d} {D : List ℕ}

structure HitOrder (T : RowTests d) (D : List ℕ) : Prop where
  full : ∀ i, i ∈ D ↔ ∃ k : KeptRow T, k.val.val = i
  order : D.Pairwise (· < ·)

def readHit (D : List ℕ) (j : Fin D.length) :=
  D.toArray[j.val]'(by simp)

theorem read_hit (D : List ℕ) (j : Fin D.length) : readHit D j = D.get j := by
  simp [readHit]

variable (h : HitOrder T D)

def keptAt (j : Fin D.length) : KeptRow T :=
  let i := readHit D j
  have v : ∃ k : KeptRow T, k.val.val = i :=
    (h.full _).mp (by rw [show i = D.get j from read_hit D j]; exact List.get_mem _ _)
  have b : i < d := by obtain ⟨k,e⟩ := v; exact e ▸ k.val.isLt
  ⟨⟨i,b⟩,by
    obtain ⟨k,e⟩ := v
    have u : (⟨i,b⟩ : Fin d) = k.val := Fin.ext e.symm
    rw [u]; exact k.property⟩

def locateHit (i : KeptRow T) : Fin D.length :=
  ⟨D.idxOf i.val.val,List.idxOf_lt_length_iff.mpr ((h.full _).mpr ⟨i,rfl⟩)⟩

theorem locate_hit (i : KeptRow T) : keptAt h (locateHit h i) = i := by
  apply Subtype.ext
  apply Fin.ext
  change readHit D (locateHit h i) = i.val.val
  rw [read_hit]
  simp [locateHit]

theorem kept_injective : Injective (keptAt h) := by
  intro i j e
  have t : readHit D i = readHit D j := congrArg (fun k : KeptRow T => k.val.val) e
  rw [read_hit,read_hit] at t
  have u := List.nodup_iff_pairwise_ne.mpr (h.order.imp fun w => ne_of_lt w)
  exact (List.nodup_iff_injective_get.mp u) t

def hitEquiv : Fin D.length ≃ KeptRow T :=
  ⟨keptAt h,locateHit h,fun _ => kept_injective h (locate_hit h _),locate_hit h⟩

include h in
theorem hit_size : D.length = Fintype.card (KeptRow T) := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (hitEquiv h)

end SparseFO
