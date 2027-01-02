module
public import SparseFO.Routes

@[expose] public section
open Finset
open scoped Classical
namespace SparseFO

variable {X : Type} {E : X → X → Prop} {s : Finset X} {h t n : ℕ}

def Travel (F : X → X → Prop) (U : Finset X) (x : X) : ℕ → X → Prop
  | 0, _ => False
  | l+1, y => F x y ∨ ∃ z, Travel F U x l z ∧ z ∉ U ∧ F z y

noncomputable def BranchMarks (R : Routes E s t h) := univ.image R.root

def StepOf (R : Routes E s t h) (H : Fin t → Fin t → Prop) (x y : X) :=
  ∃ i j, i < j ∧ H i j ∧ ∃ k, k < h ∧ R.path i j k = x ∧ R.path i j (k+1) = y

theorem step_in_graph (R : Routes E s t h) (H : Fin t → Fin t → Prop) (x y : X) :
    StepOf R H x y → E x y := by
  rintro ⟨i,j,ij,_,k,kh,rfl,rfl⟩
  exact R.edge i j ij k kh

theorem follow_track (R : Routes E s t h) {H : Fin t → Fin t → Prop}
    {i j : Fin t} (ij : i < j) (hit : H i j) (k : ℕ) (hk : k < h) (kn : k < n) :
    Travel (StepOf R H) (BranchMarks R) (R.root i) n (R.path i j (k+1)) := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => exact Or.inl ⟨i,j,ij,hit,0,hk,R.start i j ij,rfl⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      refine Or.inr ⟨_,ih (by omega) (by omega : k < n),?_,i,j,ij,hit,k+1,hk,rfl,rfl⟩
      intro bad
      obtain ⟨a,_,e⟩ := mem_image.mp bad
      exact R.away _ _ ij (k+1) (by omega) hk a e.symm

theorem stay_on_track (R : Routes E s t h) {H : Fin t → Fin t → Prop}
    {i : Fin t} {y : X} (go : Travel (StepOf R H) (BranchMarks R) (R.root i) n y) :
    ∃ j, i < j ∧ H i j ∧ ∃ k, 0 < k ∧ k ≤ h ∧ R.path i j k = y := by
  induction n generalizing y with
  | zero => exact False.elim go
  | succ n ih =>
    rcases go with ⟨a,j,aj,hit,k,kh,e,rfl⟩|⟨z,past,out,a,j,aj,hit,k,kh,e,rfl⟩
    · have zero : k = 0 := by
        by_contra bad
        exact R.away _ _ aj k (by omega) kh i e
      rw [zero,R.start a j aj] at e
      obtain rfl := R.inj e
      exact ⟨j,aj,hit,k+1,by omega,kh,rfl⟩
    obtain ⟨b,ib,_,l,hl,lh,rfl⟩ := ih past
    have lt : l < h := by
      by_contra! bad
      apply out
      rw [le_antisymm lh bad,R.stop i b ib]
      exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨rfl,rfl,rfl⟩ := track_interior R ib aj hl lt kh.le e.symm
    exact ⟨_,ib,hit,_,Nat.succ_pos _,kh,rfl⟩

theorem travel_edges (R : Routes E s t h) (H : Fin t → Fin t → Prop)
    (le : h ≤ n) (i j : Fin t) :
    Travel (StepOf R H) (BranchMarks R) (R.root i) n (R.root j) ↔ i < j ∧ H i j := by
  have := R.pos
  constructor
  · intro go
    obtain ⟨b,ib,hit,k,hk,kh,e⟩ := stay_on_track R go
    have eq : k = h := by
      by_contra bad
      exact R.away _ _ ib k hk (by omega) j e
    rw [eq,R.stop i b ib] at e
    exact R.inj e ▸ And.intro ib hit
  rintro ⟨ij,hit⟩
  have go := follow_track R ij hit (h-1) (by omega) (by omega : h-1 < n)
  rw [show h-1+1 = h by omega,R.stop i j ij] at go
  exact go

end SparseFO
