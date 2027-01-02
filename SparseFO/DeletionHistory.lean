module
public import SparseFO.ClusterLayout

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

/-- On the live set of a child, every earlier center can still be reached
in its own earlier graph. The shortcut supports already used are absent. -/
structure PrefixRun {X : Type} (G : X → X → Prop) (R n : ℕ) (S : Finset X) where
  past : DeletionRun G R n
  back : ∀ x ∈ S, ∀ i, Within G (past.live i) x R (past.c i)
  missing : ∀ i, past.c i ∉ S
  removed : ∀ i j, i < j → ∀ x ∈ past.path i j, x ∉ S

variable {X : Type} {G : X → X → Prop} {S C : Finset X} {R n : ℕ}

def FreshRun (G : X → X → Prop) (R : ℕ) (S : Finset X) : PrefixRun G R 0 S where
  past := ⟨Fin.elim0,Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,
    fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  back _ _ i := i.elim0
  missing i := i.elim0
  removed i := i.elim0

structure PathChoice (H : PrefixRun G R n S) (C : Finset X) where
  center : X
  mem : center ∈ C
  near : ∀ x ∈ C, Within G (· ∈ S) center R x
  leg : Fin n → Finset X
  short : ∀ i, (leg i).card ≤ R+1
  sub : ∀ i, ∀ x ∈ leg i, H.past.live i x
  path : ∀ i, Within G (· ∈ leg i) center R (H.past.c i)

theorem paths_exist {r : ℕ} (H : PrefixRun G (3*r) n S) (A : Layout G r S) (j : BlockId A) :
    Nonempty (PathChoice H (ClusterPiece A j)) := by
  obtain ⟨x,m,h⟩ := piece_center A j
  choose P a b c using fun i => path_support (H.back x (piece_sub A j m) i)
  exact ⟨x,m,h,P,a,b,c⟩

variable {H : PrefixRun G R n S}

def Cleared (p : PathChoice H C) := insert p.center (univ.biUnion p.leg)

def NextSet (p : PathChoice H C) := C \ Cleared p

theorem cleared_bound (p : PathChoice H C) : (Cleared p).card ≤ 1+n*(R+1) := by
  have a : (univ.biUnion p.leg).card ≤ n*(R+1) := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := univ) (fun i _ => p.short i)
  exact (card_insert_le _ _).trans (by omega)

theorem next_size (p : PathChoice H C) : (NextSet p).card < C.card := by
  apply card_lt_card
  exact ⟨sdiff_subset,fun sub => (mem_sdiff.mp (sub p.mem)).2 (mem_insert_self _ _)⟩

def AdvanceHistory (s : Simple G) (p : PathChoice H C) (sub : C ⊆ S) :
    PrefixRun G R (n+1) (NextSet p) := by
  let d := H.past
  let c : Fin (n+1) → X := Fin.lastCases p.center d.c
  let L : Fin (n+1) → X → Prop := Fin.lastCases (· ∈ S) d.live
  let T : Fin (n+1) → Fin (n+1) → Finset X :=
    Fin.lastCases (fun _ => ∅) (fun i => Fin.lastCases (p.leg i) (d.path i))
  have last (i : Fin (n+1)) : ¬ Fin.last n < i := not_lt.mpr (Fin.le_last _)
  have old : NextSet p ⊆ S := (sdiff_subset.trans sub)
  have avoid (x) (a : x ∈ Cleared p) : x ∉ NextSet p := fun m => (mem_sdiff.mp m).2 a
  refine ⟨⟨c,L,T,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [c,L] using sub p.mem
    | cast i => simpa [c,L] using d.present i
  · intro i j lt
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [last,c,L] at lt ⊢
    · exact H.missing _
    exact d.gone _ _ lt
  · intro i j lt
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [last,T,L] at lt ⊢
    · exact p.sub _
    exact d.inside _ _ lt
  · intro i j lt
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [last,T] at lt ⊢
    · exact p.short _
    exact d.length _ _ lt
  · intro i j lt
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [last,c,T] at lt ⊢
    · exact p.path _
    exact d.walks _ _ lt
  · intro i j k lt gt
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      cases k using Fin.lastCases <;> simp [last,T,L] at lt gt ⊢
    · exact H.removed _ _ lt
    exact d.deleted _ _ _ lt gt
  · intro x hx i
    cases i using Fin.lastCases with
    | last => simpa [c,L] using path_back s (p.near x (mem_sdiff.mp hx).1)
    | cast i => simpa [c,L,d] using H.back x (old hx) i
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [c] using avoid _ (mem_insert_self p.center _)
    | cast i => simpa [c,d] using (fun a => H.missing i (old a) : H.past.c i ∉ NextSet p)
  intro i j lt
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [last,T] at lt ⊢
  · exact fun _ a => avoid _ (mem_insert_of_mem (mem_biUnion.mpr ⟨_,mem_univ _,a⟩))
  exact fun _ a m => H.removed _ _ lt _ a (old m)

end
end SparseFO
