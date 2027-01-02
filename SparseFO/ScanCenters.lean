module
public import SparseFO.ScanForms

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section

variable {P : Type} {q z : ℕ} {U V : Finset ℕ} {B C : Ink P}
theorem scan_covered_budget (free : z ∉ V)
    (b : ScanInk P (q+1) B) (c : ScanInk P (q+1) C) :
    Budget (ScanInk P (q+1)) (q+1) V (CoveredTest q z V B C) := by
  let F : GTest P := fun G S a => B G (a z) ∧ ∀ i : V, ¬ Within G.E S (a i) (Span q) (a z)
  have body : Budget (ScanInk P (q+1)) q (insert z V) F := by
    unfold F
    apply budget_and
    · exact .enlarge (singleton_subset_iff.mpr (mem_insert_self _ _)) (.mark b)
    exact .all (fun i : V => .neg (.enlarge (insert_subset (mem_insert_of_mem i.property)
      (singleton_subset_iff.mpr (mem_insert_self _ _))) (.dist le_rfl)))
  let D : GTest P := fun G _ a => ∀ i : V, C G (a i)
  have guard : Budget (ScanInk P (q+1)) (q+1) V D :=
    .all (fun i : V => .enlarge (singleton_subset_iff.mpr i.property) (.mark c))
  have eq : CoveredTest q z V B C = fun G S a => D G S a ∧ Quantify z F G S a := by
    have ne (i : V) : i.val ≠ z := fun e => free (e ▸ i.property)
    funext G S a
    simp only [CoveredTest,D,F,Quantify,update_self,update_of_ne (ne _)]
  rw [eq]
  exact budget_and guard (.ex free body)

theorem scan_covered_form (free : z ∉ U) (b : ScanInk P (q+1) B)
    (c : ScanInk P (q+1) C) (cover : LocalCover q B C) :
    ScanLocalForm (q+1) U (FarInk q U B) := by
  apply scan_form_partition (fun i => Full (OnInk C i)) (fun _ m => scan_form_ink c m)
  intro V sub
  by_cases n : V.Nonempty
  · refine ⟨_,scan_form_atom sub n (scan_covered_budget (fun m => free (sub m)) b c)
      (covered_local z n cover),?_⟩
    intro G a _ eq
    constructor
    · rintro ⟨_,x,m,h,f⟩
      exact ⟨x,m,h,fun i hi near => f ⟨i,(eq i hi).mpr (cover.detect G _ _ h near)⟩ near⟩
    rintro ⟨x,m,h,f⟩
    exact ⟨fun i => (eq _ (sub i.property)).mp i.property,x,m,h,fun i => f _ (sub i.property)⟩
  refine ⟨_,scan_form_bit b,?_⟩
  intro G a _ eq
  constructor
  · rintro ⟨x,m,h⟩
    exact ⟨x,m,h,fun i hi near => n ⟨i,(eq i hi).mpr (cover.detect G _ _ h near)⟩⟩
  exact fun ⟨x,m,h,_⟩ => ⟨x,m,h⟩

def ScanCluster (M : Ink P) (q : ℕ) : Ink P :=
  fun G x => M G x ∧ ScanAround M (2*Span q) G x

def ScanRemainder (M : Ink P) (q : ℕ) : Ink P :=
  fun G x => M G x ∧ ¬ ScanAround M (2*Span q) G x

theorem scan_cluster_cover (M : Ink P) (q : ℕ) :
    LocalCover q (ScanCluster M q) (ScanAround M (3*Span q)) := by
  have unique (G : Canvas P) (x y : G.X) (a : ScanOne M G x) (b : ScanOne M G y) : x = y := by
    obtain ⟨_,_,_,e⟩ := scan_present (M := M) (G := G) ⟨x,scan_one a⟩
    exact ((e x).mp a).trans ((e y).mp b).symm
  constructor
  · rintro G x y ⟨v,_,a,p⟩ ⟨w,_,b,r⟩
    obtain rfl := unique G v w a b
    exact distance_join (distance_turn p) r (by rw [Span]; omega)
  · rintro G x y ⟨v,_,a,p⟩ ⟨_,w,_,b,r⟩
    obtain rfl := unique G v w a b
    exact distance_join (distance_turn p) r (by rw [Radius]; omega)
  rintro G x y ⟨_,v,m,a,p⟩ r
  exact ⟨v,m,a,distance_join p (distance_turn r) (by omega)⟩

theorem scan_cluster_marks {M : Ink P} (a : ScanInk P (q+1) M) :
    ScanInk P (q+1) (ScanCluster M q) ∧ ScanInk P (q+1) (ScanRemainder M q) ∧
    ScanInk P (q+1) (ScanAround M (3*Span q)) := by
  rw [ScanInk] at a ⊢
  exact ⟨.inter a (.around _ a),.diff a (.around _ a),.around _ a⟩

theorem scan_touch_decreases (G : Canvas P) (a : ℕ → G.X) {M : Ink P}
    (present : ∃ x, G.live x ∧ M G x) (no : ¬ FarInk q U (ScanCluster M q) G a) :
    (Touching G a U (ScanRemainder M q) q).card < (Touching G a U M q).card := by
  obtain ⟨v,m,mv,e⟩ := scan_present (G := G) (M := M) present
  have hit : ∃ i ∈ U, Within G.E G.live (a i) (Span q) v := by
    by_contra! bad
    exact no ⟨v,m,⟨mv,v,m,(e _).mpr rfl,within_longer (r := 0) ⟨m,rfl⟩ (Nat.zero_le _)⟩,bad⟩
  obtain ⟨i,hi,path⟩ := hit
  apply card_lt_card
  constructor
  · intro j hj
    obtain ⟨m0,x,hx,⟨mx,_⟩,p⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨m0,x,hx,mx,p⟩
  intro sub
  obtain ⟨_,x,_,⟨_,out⟩,p⟩ := mem_filter.mp
    (sub (mem_filter.mpr ⟨hi,v,m,mv,path⟩))
  exact out ⟨v,m,(e _).mpr rfl,distance_join (distance_turn path) p (by omega)⟩

end
end SparseFO
