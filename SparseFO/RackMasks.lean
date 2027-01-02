module
public import SparseFO.RackViews

@[expose] public section
open Function Finset
namespace SparseFO

/-- A fixed, finite table. Its entire domain is bounded by the arity
of the original vocabulary, also in recursive calls. -/
abbrev MaskDeck (b : ℕ) :=
  ∀ i : Fin (b+1), ∀ J : Finset (Fin i.val), OldPosition J ≃ Fin (Fintype.card (OldPosition J))

variable {b k m : ℕ} {L : ℕ → Type} {T : Type}

def AlignedMasks (σ : MaskDeck b) :=
  ∀ (i : Fin (b+1)) (J : Finset (Fin i.val)), σ i J = numberedSlice _ J

def standardDeck (b : ℕ) : MaskDeck b := fun _ J => numberedSlice _ J

theorem deck_aligned (b : ℕ) : AlignedMasks (standardDeck b) := fun _ _ => rfl

theorem masks_exist (b : ℕ) : ∃ σ : MaskDeck b, AlignedMasks σ :=
  ⟨fun _ J => numberedSlice _ J,fun _ _ => rfl⟩

theorem masks_finite (b : ℕ) : Finite (MaskDeck b) := by
  unfold MaskDeck
  infer_instance

def readMasks (σ : MaskDeck b) : SliceOrder :=
  fun n J => if h : n < b+1 then σ ⟨n,h⟩ J else numberedSlice n J

def readLayout (σ : MaskDeck b) (L : ℕ → Type) : SliceLayout L :=
  fun n _ => readMasks σ n

theorem rack_arity (a : Fits L (k+1)) (n : ℕ) (r : L n) : n ≤ k+2 := by
  cases n with
  | zero => omega
  | succ n => exact Nat.succ_le_succ (a n r)

theorem read_layout {σ : MaskDeck b} (ok : AlignedMasks σ)
    (a : Fits L (k+1)) (le : k+2 ≤ b) : readLayout σ L = numericLayout L := by
  funext n r J
  have h : n < b+1 := Nat.lt_succ_of_le ((rack_arity a n r).trans le)
  exact (dite_eq_left h).trans (ok ⟨n,h⟩ J)

def readChild (σ : MaskDeck b) (D : InputFamily L (m+1)) (H : Rack T m) :=
  childData (readMasks σ) (nextBits D) (Equiv.refl _) H.point H.ink H.link

theorem read_child {σ : MaskDeck b} (ok : AlignedMasks σ) (a : Fits L (k+1))
    (le : k+2 ≤ b) (D : InputFamily L (m+1)) (H : Rack T m) :
    readChild σ D H = rackChild D H := by
  have eq (n) (r : L n) : readMasks σ n = numberedSlice n :=
    congrFun (congrFun (read_layout ok a le) n) r
  have atCell : childCell (readMasks σ) (nextBits D) (findSources H.point (Equiv.refl _))
        H.ink H.link = childCell numberedSlice (nextBits D) (findSources H.point (Equiv.refl _))
          H.ink H.link := by
    funext n r v
    cases r with
    | old | edge | color => rfl
    | cut r J t => rw [childCell,childCell,eq _ r]
  dsimp only [readChild,rackChild,childData]
  rw [atCell]

end SparseFO
