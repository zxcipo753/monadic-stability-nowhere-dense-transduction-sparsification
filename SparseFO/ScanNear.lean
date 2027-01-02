module
public import SparseFO.ScanFar

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section

variable {P : Type} {q z i : ℕ} {U V : Finset ℕ}

def ScanAnchored (D : ScanWitnessFamily P q z U) (V : Finset ℕ) (i : ℕ) : GTest P :=
  fun G S a => (∀ j : V, Within G.E S (a i) (2*Span q) (a j)) ∧
    ∃ x, S x ∧ Within G.E S (a i) (Span q) x ∧ D.part V G S (update a z x)

theorem scan_anchor_budget (D : ScanWitnessFamily P q z U) (free : z ∉ U) (sub : V ⊆ U) (hi : i ∈ V) :
    Budget (ScanInk P (q+1)) (q+1) V (ScanAnchored D V i) := by
  let F := fun (G : Canvas P) S a => CloseTo P i z (Span q) G S a ∧ D.part V G S a
  have body : Budget (ScanInk P (q+1)) q (insert z V) F := by
    refine budget_and (.enlarge (insert_subset (mem_insert_of_mem hi)
      (singleton_subset_iff.mpr (mem_insert_self _ _))) (.dist le_rfl)) ?_
    exact budget_raise (D.syntaxOk V sub) (fun _ => scan_next) le_rfl
  let T : GTest P := fun G S a => ∀ j : V, Within G.E S (a i) (2*Span q) (a j)
  have guard : Budget (ScanInk P (q+1)) (q+1) V T :=
    .all (fun j : V => .enlarge (insert_subset hi (singleton_subset_iff.mpr j.property))
      (.dist (by rw [Span]; omega)))
  have ne : i ≠ z := fun e => free (e ▸ sub hi)
  have eq : ScanAnchored D V i = fun G S a => T G S a ∧ Quantify z F G S a := by
    funext G S a
    simp only [ScanAnchored,T,Quantify,F,CloseTo,update_self,update_of_ne ne]
  rw [eq]
  exact budget_and guard (.ex (fun m => free (sub m)) body)

theorem scan_anchor_local (D : ScanWitnessFamily P q z U) (sub : V ⊆ U) (hi : i ∈ V) :
    LocalAt (q+1) V (ScanAnchored D V i) := by
  constructor
  · intro G a _ h j hj k hk
    exact distance_join (distance_turn (h.1 ⟨j,hj⟩)) (h.1 ⟨k,hk⟩) (by rw [Span]; omega)
  intro G a m S inc balls
  have e (x) := distance_fixed inc balls hi (by rw [Radius]; omega : Span q ≤ Radius (q+1)) x
  refine and_congr (forall_congr' fun j : V =>
    distance_fixed inc balls hi (by rw [Radius]; omega) (a j)) ?_
  refine exists_congr fun x => ?_
  have body (mx : G.live x) (near : Within G.E G.live (a i) (Span q) x) :
      D.part V G S (update a z x) ↔ Full (D.part V) G (update a z x) := by
    apply D.fixed V sub G _ (updated_ground m Subset.rfl _ mx) S inc
    intro j hj y walk
    by_cases eq : j = z
    · rw [eq,update_self] at walk
      exact balls i hi y (distance_join near walk (by rw [Radius]; omega))
    rw [update_of_ne eq] at walk
    exact balls j ((mem_insert.mp hj).resolve_left eq) y (within_longer walk (by rw [Radius]; omega))
  constructor
  · rintro ⟨mx,p,h⟩
    exact ⟨inc _ mx,(e x).mp p,(body (inc _ mx) ((e x).mp p)).mp h⟩
  rintro ⟨mx,p,h⟩
  exact ⟨within_end ((e x).mpr p),(e x).mpr p,(body mx p).mpr h⟩

def ScanNearCase (D : ScanWitnessFamily P q z U) (i : ℕ) : Answer P :=
  fun G a => ∃ x, G.live x ∧ Within G.E G.live (a i) (Span q) x ∧
    Full (D.part U) G (update a z x)

theorem scan_near_case (free : z ∉ U) (D : ScanWitnessFamily P q z U) (hi : i ∈ U) :
    ScanLocalForm (q+1) U (ScanNearCase D i) := by
  apply scan_form_partition (fun j => Full (CloseTo P i j (2*Span q)))
    (fun _ hj => scan_form_distance P hi hj (by rw [Span]; omega))
  intro V sub
  by_cases h : i ∈ V
  · refine ⟨_,scan_form_atom sub ⟨i,h⟩ (scan_anchor_budget D free sub h) (scan_anchor_local D sub h),?_⟩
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
  refine ⟨_,scan_form_const False,?_⟩
  intro G a m eq
  exact (h ((eq i hi).mpr (within_longer (r := 0) ⟨m i hi,rfl⟩ (Nat.zero_le _)))).elim

theorem scan_witness_cases (free : z ∉ U) (D : ScanWitnessFamily P q z U) :
    ScanLocalForm (q+1) U (Full (Quantify z (D.part U))) := by
  have near := scan_form_some (f := fun i : U => ScanNearCase D i) (fun i => scan_near_case free D i.property)
  apply scan_form_congr (scan_form_or near (scan_far_case free D))
  intro G a _
  constructor
  · rintro (⟨_,x,mx,_,bit⟩|⟨x,mx,bit,_⟩) <;> exact ⟨x,mx,bit⟩
  rintro ⟨x,mx,bit⟩
  by_cases hit : ∃ i ∈ U, Within G.E G.live (a i) (Span q) x
  · obtain ⟨i,hi,p⟩ := hit
    exact Or.inl ⟨⟨i,hi⟩,x,mx,p,bit⟩
  exact Or.inr ⟨x,mx,bit,fun i hi p => hit ⟨i,hi,p⟩⟩

end
end SparseFO
