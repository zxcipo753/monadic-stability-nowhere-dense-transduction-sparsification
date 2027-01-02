module
public import SparseFO.MinimumFee

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} {x y : X} {l : List X}

def Starts (q : X → Prop) (prior : Prop) : List X → ℕ
  | [] => 0
  | v :: vs => (if ¬ prior ∧ q v then 1 else 0) + Starts q (q v) vs

def PlaceBefore (x y : X) : List X → List X
  | [] => []
  | v :: vs => if y = v then x :: v :: vs else v :: PlaceBefore x y vs

theorem placed_list (member : y ∈ l) : (PlaceBefore x y l).Perm (x :: l) := by
  induction l with
  | nil => simp at member
  | cons v vs ih =>
    rw [PlaceBefore]
    split
    · exact List.Perm.refl _
    rename_i h
    exact ((ih ((List.mem_cons.mp member).resolve_left h)).cons v).trans (.swap x v vs)

theorem insertion_cost (q : X → Prop) (p : Prop) (x y : X) (l : List X) :
    Starts q p (PlaceBefore x y l) ≤ Starts q p l + if ¬ (q x ↔ q y) then 1 else 0 := by
  induction l generalizing p with
  | nil => simp [PlaceBefore,Starts]
  | cons v vs ih =>
    rw [PlaceBefore]
    split
    · subst v
      simp only [Starts]
      split_ifs <;> first | omega | tauto
    rw [Starts,Starts,add_assoc]
    exact Nat.add_le_add_left (ih _) _

variable [Fintype X] {U : Finset X} {R : X → X → Prop} {w : X → ℕ}

def DoubleWeight (R : X → X → Prop) (w : X → ℕ) (e : X × X) (z : X) :=
  w z + if Disagrees R e z then w z else 0

/-- The choice rule refers only to current weights. Ties are unrestricted. -/
inductive GreedyList (R : X → X → Prop) : Finset X → (X → ℕ) → List X → Prop where
  | stop (U : Finset X) (w : X → ℕ) (h : U.card ≤ 1) : GreedyList R U w U.toList
  | next {U : Finset X} {w : X → ℕ} (e : X × X) (h : e ∈ U.offDiag)
      (best : ∀ t ∈ U.offDiag, Fee R w e ≤ Fee R w t) {l : List X}
      (rest : GreedyList R (U.erase e.1) (DoubleWeight R w e) l) :
      GreedyList R U w (PlaceBefore e.1 e.2 l)

theorem greedy_exists (R : X → X → Prop) (U : Finset X) (w : X → ℕ) :
    ∃ l, GreedyList R U w l := by
  induction U using Finset.strongInductionOn generalizing w with
  | _ U ih =>
    by_cases h : U.card ≤ 1
    · exact ⟨_,.stop U w h⟩
    obtain ⟨a,s,b,t,d⟩ := one_lt_card.mp (lt_of_not_ge h)
    have u : U.offDiag.Nonempty := ⟨(a,b),mem_offDiag.mpr ⟨s,t,d⟩⟩
    obtain ⟨e,p,z⟩ := exists_min_image U.offDiag (Fee R w) u
    obtain ⟨l,g⟩ := ih _ (erase_ssubset (mem_offDiag.mp p).1) (DoubleWeight R w e)
    exact ⟨_,.next e p z g⟩

theorem greedy_list (h : GreedyList R U w l) : l.Nodup ∧ l.toFinset = U := by
  induction h with
  | stop => exact ⟨nodup_toList _,toList_toFinset _⟩
  | @next U w e hm _ l _ ih =>
    obtain ⟨a,b,d⟩ := mem_offDiag.mp hm
    have mem : e.2 ∈ l := List.mem_toFinset.mp (by rw [ih.2]; exact mem_erase.mpr ⟨d.symm,b⟩)
    have p := placed_list (x := e.1) mem
    refine ⟨p.nodup_iff.mpr (List.nodup_cons.mpr ⟨?_,ih.1⟩),?_⟩
    · intro t
      have u := List.mem_toFinset.mpr t
      rw [ih.2] at u
      exact notMem_erase _ _ u
    have eq : (PlaceBefore e.1 e.2 l).toFinset = (e.1 :: l).toFinset := by
      ext v
      simp only [List.mem_toFinset,p.mem_iff]
    rw [eq,List.toFinset_cons,ih.2,insert_erase a]

end
end SparseFO
