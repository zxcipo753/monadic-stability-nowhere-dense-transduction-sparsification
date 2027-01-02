module
public import SparseFO.ScriptFar

@[expose] public section
open Function Finset
namespace SparseFO
variable {P : Type} {q z i : ℕ} {U V : Finset ℕ}

def anchorScript (D : ScanWitnessFamily P q z U) (code : ActiveScript D) (free : z ∉ U) (sub : V ⊆ U) (hi : i ∈ V) :
    TestScript (ColumnScript P (q+1)) (q+1) V (ScanAnchored D V i) := by
  let F := fun (G : Canvas P) S a => CloseTo P i z (Span q) G S a ∧ D.part V G S a
  have body : TestScript (ColumnScript P (q+1)) q (insert z V) F := by
    refine jointScript (.enlarge (insert_subset (mem_insert_of_mem hi)
      (singleton_subset_iff.mpr (mem_insert_self _ _))) (.dist le_rfl)) ?_
    exact widenScript (fun _ => liftColumn) (code V sub) le_rfl
  let T : GTest P := fun G S a => ∀ j : V, Within G.E S (a i) (2*Span q) (a j)
  have guard : TestScript (ColumnScript P (q+1)) (q+1) V T :=
    .all (fun j : V => .enlarge (insert_subset hi (singleton_subset_iff.mpr j.property))
      (.dist (by rw [Span]; omega)))
  have ne : i ≠ z := fun e => free (e ▸ sub hi)
  have eq : ScanAnchored D V i = fun G S a => T G S a ∧ Quantify z F G S a := by
    funext G S a
    simp only [ScanAnchored,T,Quantify,F,CloseTo,update_self,update_of_ne ne]
  rw [eq]
  exact jointScript guard (.ex (fun m => free (sub m)) body)

def nearScript (free : z ∉ U) (D : ScanWitnessFamily P q z U) (code : ActiveScript D) (hi : i ∈ U) :
    LocalScript (q+1) U (ScanNearCase D i) := by
  apply scriptPartition (fun j => Full (CloseTo P i j (2*Span q)))
    (fun _ hj => scriptDistance P hi hj (by rw [Span]; omega))
  intro V sub
  by_cases h : i ∈ V
  · refine ⟨_,scriptAtom sub ⟨i,h⟩ (anchorScript D code free sub h) (scan_anchor_local D sub h),?_⟩
    intro G a m eq
    have keep (x) (mx : G.live x) (near : Within G.E G.live (a i) (Span q) x) :
        Full (D.part V) G (update a z x) ↔ Full (D.part U) G (update a z x) := by
      apply D.drop V sub G _ (updated_ground m Subset.rfl _ mx)
      intro j hj out p
      rw [update_self,update_of_ne (show j ≠ z from fun e => free (e ▸ hj))] at p
      exact out ((eq j hj).mpr (distance_join near (distance_turn p) (by omega)))
    constructor
    · rintro ⟨_,x,mx,near,bit⟩
      exact ⟨x,mx,near,(keep x mx near).mp bit⟩
    rintro ⟨x,mx,near,bit⟩
    exact ⟨fun j => (eq _ (sub j.property)).mp j.property,x,mx,near,(keep x mx near).mpr bit⟩
  refine ⟨_,scriptConst False,?_⟩
  intro G a m eq
  exact (h ((eq i hi).mpr (within_longer (r := 0) ⟨m i hi,rfl⟩ (Nat.zero_le _)))).elim

def witnessScript (free : z ∉ U) (D : ScanWitnessFamily P q z U) (code : ActiveScript D) :
    LocalScript (q+1) U (Full (Quantify z (D.part U))) := by
  have near := scriptSome (f := fun i : U => ScanNearCase D i) (fun i => nearScript free D code i.property)
  apply scriptConvert (scriptOr near (farCaseScript free D code))
  intro G a _
  constructor
  · rintro (⟨_,x,mx,_,bit⟩|⟨x,mx,bit,_⟩) <;> exact ⟨x,mx,bit⟩
  rintro ⟨x,mx,bit⟩
  by_cases hit : ∃ i ∈ U, Within G.E G.live (a i) (Span q) x
  · obtain ⟨i,hi,p⟩ := hit
    exact Or.inl ⟨⟨i,hi⟩,x,mx,p,bit⟩
  exact Or.inr ⟨x,mx,bit,fun i hi p => hit ⟨i,hi,p⟩⟩

end SparseFO
