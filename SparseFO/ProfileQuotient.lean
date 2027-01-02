module
public import SparseFO.RowQuotients
import all SparseFO.Role

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section

variable {I : Type} {X : I → Type} [DecidableEq I] {R : Matrix X} {i : I} {k L : ℕ}

abbrev ProfileSort (R : Matrix X) (i : I) (k L : ℕ) :=
  ↥(Set.range (fun a : Presentation R i k L => Promote R i a.val))

def ProfileClass (a : Presentation R i k L) : ProfileSort R i k L := ⟨_,a,rfl⟩

theorem profile_total (u : ProfileSort R i k L) :
    ∃ a : Presentation R i k L, ProfileClass a = u := by
  obtain ⟨a,eq⟩ := u.property
  exact ⟨a,Subtype.ext eq⟩

theorem positions_determine (a b : Presentation R i k L) (s : Finset (Fin k))
    (enough : 2*L+1 ≤ s.card) (same : ∀ j ∈ s, a.val j = b.val j) :
    ProfileClass a = ProfileClass b := by
  apply Subtype.ext
  change Promote R i a.val = Promote R i b.val
  funext x
  let u := Line R i a.val x
  let v := Line R i b.val x
  let A := Errors u (Vote u)
  let B := Errors v (Vote v)
  have ha : A.card ≤ L := a.property.2 x
  have hb : B.card ≤ L := b.property.2 x
  have small : (A ∪ B).card < s.card := by
    have := card_union_le A B
    omega
  obtain ⟨j,hj,out⟩ := exists_mem_notMem_of_card_lt_card small
  have e : u j = Vote u := by
    by_contra bad
    exact out (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,bad⟩))
  have f : v j = Vote v := by
    by_contra bad
    exact out (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,bad⟩))
  have t : u j = v j := by simp only [u,v,Line,same j hj]
  exact e.symm.trans (t.trans f)

theorem profile_list_rule (R : Matrix X) (i : I) (big : 4*L < k) :
    2*(2*L+1)-1 ≤ k ∧ Surjective (ProfileClass (R := R) (i := i) (k := k) (L := L)) ∧
      ∀ a b : Presentation R i k L, ∀ s : Finset (Fin k), 2*L+1 ≤ s.card →
        (∀ j ∈ s, a.val j = b.val j) → ProfileClass a = ProfileClass b :=
  ⟨by omega,profile_total,positions_determine⟩

/-- A recursive call with a promoted object uses actual profile classes. -/
theorem profile_tree (R : Matrix X) (i : I) (s : List I) (k L d : ℕ)
    (t : Tree (Stage R k L s (fun u : ProfileSort R i k L => u.val)) d (fun _ => True)) :
    Tree (Stage R k L s (fun a : Presentation R i k L => Promote R i a.val)) d
      (fun _ => True) := by
  let D := Stage R k L s (fun u : ProfileSort R i k L => u.val)
  let T := Stage R k L s (fun a : Presentation R i k L => Promote R i a.val)
  suffices ∀ (n : ℕ) (S : ProfileSort R i k L → Prop), Tree D n S →
      Tree T n (fun a => S (ProfileClass a)) from this d (fun _ => True) t
  intro n
  induction n with
  | zero =>
    rintro S ⟨u,m⟩
    obtain ⟨a,rfl⟩ := profile_total u
    exact ⟨a,m⟩
  | succ n ih =>
    rintro S ⟨x,l,r⟩
    exact ⟨x,ih _ l,ih _ r⟩

theorem reduced_promotion_bound [Finite I] (R : Matrix X) (i : I) (s : List I)
    (nd : s.Nodup) (fresh : i ∉ s) (d k L : ℕ) (lpos : 1 ≤ L)
    (big : 2*(L^2+L) < k) (room : 2^(d+1)*L < k)
    (low : ¬ Tree (ObjectRow R i) (d+1) (fun _ => True)) :
    (¬ Tree (Stage (ReducedMatrix R) k L s (ObjectRow (ReducedMatrix R) i))
      (d+1) (fun _ => True)) ∧
    (¬ Tree (Stage (ReducedMatrix R) k L s
      (fun u : ProfileSort (ReducedMatrix R) i k L => u.val)) d (fun _ => True)) := by
  obtain ⟨ordinary,promoted⟩ := role_rank (ReducedMatrix R) i s nd fresh d k L lpos big room
    (quotient_separates R i) (quotient_rank R i d low)
  exact ⟨ordinary,fun t => promoted (profile_tree _ _ _ _ _ _ t)⟩

end
end SparseFO
