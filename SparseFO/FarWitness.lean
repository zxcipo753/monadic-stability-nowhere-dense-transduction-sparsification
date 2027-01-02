module
public import SparseFO.LocalCases

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section

variable {P : Type} {q z : ℕ} {U V : Finset ℕ} {B C : Ink P}

def FarInk (q : ℕ) (U : Finset ℕ) (B : Ink P) : Answer P :=
  fun G a => ∃ x, G.live x ∧ B G x ∧ ∀ i ∈ U, ¬ Within G.E G.live (a i) (Span q) x

structure LocalCover (q : ℕ) (B C : Ink P) : Prop where
  diameter : ∀ G x y, C G x → C G y → Within G.E G.live x (Span (q+1)) y
  reach : ∀ G x y, C G x → B G y → Within G.E G.live x (Radius (q+1)) y
  detect : ∀ G x y, B G y → Within G.E G.live x (Span q) y → C G x

def CoveredTest (q _z : ℕ) (V : Finset ℕ) (B C : Ink P) : GTest P :=
  fun G S a => (∀ i : V, C G (a i)) ∧ ∃ x, S x ∧ B G x ∧
    ∀ i : V, ¬ Within G.E S (a i) (Span q) x

theorem covered_budget (free : z ∉ V)
    (b : Available P (q+1) B) (c : Available P (q+1) C) :
    Budget (Available P (q+1)) (q+1) V (CoveredTest q z V B C) := by
  let F : GTest P := fun G S a => B G (a z) ∧ ∀ i : V, ¬ Within G.E S (a i) (Span q) (a z)
  have body : Budget (Available P (q+1)) q (insert z V) F := by
    unfold F
    apply budget_and
    · exact .enlarge (singleton_subset_iff.mpr (mem_insert_self _ _)) (.mark b)
    exact .all (fun i : V => .neg (.enlarge (insert_subset (mem_insert_of_mem i.property)
      (singleton_subset_iff.mpr (mem_insert_self _ _))) (.dist le_rfl)))
  let D : GTest P := fun G _ a => ∀ i : V, C G (a i)
  have guard : Budget (Available P (q+1)) (q+1) V D :=
    .all (fun i : V => .enlarge (singleton_subset_iff.mpr i.property) (.mark c))
  have eq : CoveredTest q z V B C = fun G S a => D G S a ∧ Quantify z F G S a := by
    have ne (i : V) : i.val ≠ z := fun e => free (e ▸ i.property)
    funext G S a
    simp only [CoveredTest,D,F,Quantify,update_self,update_of_ne (ne _)]
  rw [eq]
  exact budget_and guard (.ex free body)

theorem covered_local (z : ℕ) (non : V.Nonempty) (cover : LocalCover q B C) :
    LocalAt (q+1) V (CoveredTest q z V B C) := by
  refine ⟨fun G a _ h i hi j hj => cover.diameter G _ _ (h.1 ⟨i,hi⟩) (h.1 ⟨j,hj⟩),?_⟩
  intro G a _ S sub balls
  have le : Span q ≤ Radius (q+1) := by rw [Radius]; omega
  refine and_congr_right fun guard => exists_congr fun x => ?_
  have eq (i : V) := distance_fixed sub balls i.property le x
  constructor
  · rintro ⟨m,b,f⟩
    exact ⟨sub x m,b,fun i e => f i ((eq i).mpr e)⟩
  rintro ⟨_,b,f⟩
  obtain ⟨i,hi⟩ := non
  exact ⟨balls i hi x (cover.reach G _ _ (guard ⟨i,hi⟩) b),b,
    fun i e => f i ((eq i).mp e)⟩

theorem covered_form (free : z ∉ U) (b : Available P (q+1) B)
    (c : Available P (q+1) C) (cover : LocalCover q B C) :
    LocalForm (q+1) U (FarInk q U B) := by
  apply form_partition (fun i => Full (OnInk C i)) (fun _ m => form_ink c m)
  intro V sub
  by_cases n : V.Nonempty
  · refine ⟨_,form_atom sub n (covered_budget (fun m => free (sub m)) b c)
      (covered_local z n cover),?_⟩
    intro G a _ eq
    constructor
    · rintro ⟨_,x,m,h,f⟩
      exact ⟨x,m,h,fun i hi near => f ⟨i,(eq i hi).mpr (cover.detect G _ _ h near)⟩ near⟩
    rintro ⟨x,m,h,f⟩
    exact ⟨fun i => (eq _ (sub i.property)).mp i.property,x,m,h,fun i => f _ (sub i.property)⟩
  refine ⟨_,form_bit b,?_⟩
  intro G a _ eq
  constructor
  · rintro ⟨x,m,h⟩
    exact ⟨x,m,h,fun i hi near => n ⟨i,(eq i hi).mpr (cover.detect G _ _ h near)⟩⟩
  exact fun ⟨x,m,h,_⟩ => ⟨x,m,h⟩

def ChooseOne (M : Ink P) : Ink P := fun G x =>
  if h : ∃ y, G.live y ∧ M G y then x = Classical.choose h else False

theorem choose_one {M : Ink P} {G : Canvas P} {x : G.X} (h : ChooseOne M G x) :
    G.live x ∧ M G x := by
  unfold ChooseOne at h
  split at h
  · rename_i e
    exact h.symm ▸ Classical.choose_spec e
  exact h.elim

theorem choose_exists {M : Ink P} {G : Canvas P} (h : ∃ y, G.live y ∧ M G y) :
    ∃ v, G.live v ∧ M G v ∧ ∀ y, ChooseOne M G y ↔ y = v := by
  exact ⟨_,(Classical.choose_spec h).1,(Classical.choose_spec h).2,
    fun _ => by simp only [ChooseOne,dite_eq_left h]⟩

def AroundOne (M : Ink P) (d : ℕ) : Ink P := fun G x =>
  ∃ y, G.live y ∧ ChooseOne M G y ∧ Within G.E G.live y d x

def Cluster (M : Ink P) (q : ℕ) : Ink P :=
  fun G x => M G x ∧ AroundOne M (2*Span q) G x

def Remainder (M : Ink P) (q : ℕ) : Ink P :=
  fun G x => M G x ∧ ¬ AroundOne M (2*Span q) G x

theorem cluster_cover (M : Ink P) (q : ℕ) :
    LocalCover q (Cluster M q) (AroundOne M (3*Span q)) := by
  have unique (G : Canvas P) (x y : G.X) (a : ChooseOne M G x) (b : ChooseOne M G y) : x = y := by
    obtain ⟨_,_,_,e⟩ := choose_exists (M := M) (G := G) ⟨x,choose_one a⟩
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

theorem cluster_marks {M : Ink P} (a : Available P (q+1) M) :
    Available P (q+1) (Cluster M q) ∧ Available P (q+1) (Remainder M q) ∧
    Available P (q+1) (AroundOne M (3*Span q)) := by
  rw [Available] at a ⊢
  have pick : Available P (q+1) (ChooseOne M) := by
    rw [Available]
    exact .pick a (fun _ => choose_exists) (fun _ _ => choose_one)
  rw [Available] at pick
  exact ⟨.inter a (.balls _ pick),.diff a (.balls _ pick),.balls _ pick⟩

def Touching (G : Canvas P) (a : ℕ → G.X) (U : Finset ℕ) (M : Ink P) (q : ℕ) :=
  U.filter fun i => ∃ x, G.live x ∧ M G x ∧ Within G.E G.live (a i) (Span q) x

theorem touch_decreases (G : Canvas P) (a : ℕ → G.X) {M : Ink P}
    (present : ∃ x, G.live x ∧ M G x) (no : ¬ FarInk q U (Cluster M q) G a) :
    (Touching G a U (Remainder M q) q).card < (Touching G a U M q).card := by
  obtain ⟨v,m,mv,e⟩ := choose_exists (G := G) (M := M) present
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
