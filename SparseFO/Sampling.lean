module
public import SparseFO.Types
public import Mathlib.Data.Fintype.Prod

@[expose] public section
open Filter
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X I J V W : Type} {D : StructureOn L X} {M : Set X}
  {K : Structures L}

def Mean {A : Type} (U : Ultrafilter A) (p : A → Prop) := ∀ᶠ x in (U : Filter A), p x

theorem mean_congr {A : Type} (U : Ultrafilter A) {p q : A → Prop}
    (h : ∀ x, p x ↔ q x) : Mean U p ↔ Mean U q :=
  eventually_congr (Eventually.of_forall h)

theorem mean_const {A : Type} (U : Ultrafilter A) (v : Prop) :
    Mean U (fun _ => v) ↔ v := eventually_const

theorem mean_neg {A : Type} (U : Ultrafilter A) (p : A → Prop) :
    Mean U (fun x => ¬ p x) ↔ ¬ Mean U p := Ultrafilter.eventually_not

theorem over_top {R : (I → X) → Prop} (h : Over D M R) : Over D Set.univ R := by
  obtain ⟨P,i,f,m,_,e⟩ := h
  exact ⟨P,i,f,m,fun _ => Set.subset_univ _,e⟩

theorem swap_mean [Finite I] [Finite J] (low : SingletonBounds K) (mem : K X D)
    (P : Ultrafilter (I → X)) (Q : Ultrafilter (J → X))
    {R : (I → X) → (J → X) → Prop} (h : BinaryOver D M R) :
    Mean P (fun x => Mean Q (R x)) ↔ Mean Q (fun y => Mean P (fun x => R x y)) := by
  obtain ⟨_,ban⟩ := real_low low mem h
  exact limits_commute ban P Q

def Replace (σ : V → I ⊕ V) (a : V → X) (b : I → X) : V → X := Sum.elim b a ∘ σ

def Refresh (D : StructureOn L X) (U : Ultrafilter (V → X))
    (P : Ultrafilter (I → X)) (σ : V → I ⊕ V) :=
  ∀ R, Over D Set.univ R →
    (Mean U R ↔ Mean U fun a => Mean P fun x => R (Replace σ a x))

def InsertDraw (U : Ultrafilter (V → X)) (P : Ultrafilter (I → X)) (σ : V → I ⊕ V) :=
  P.bind fun x => U.map fun a => Replace σ a x

theorem inserted (U : Ultrafilter (V → X)) (P : Ultrafilter (I → X)) (σ : V → I ⊕ V)
    (R : (V → X) → Prop) :
    Mean (InsertDraw U P σ) R ↔ Mean P (fun x => Mean U fun a => R (Replace σ a x)) := by
  unfold Mean InsertDraw
  rw [show ((P.bind fun x => U.map fun a => Replace σ a x) : Filter (V → X)) =
    Filter.bind (P : Filter (I → X)) (fun x => Filter.map (fun a => Replace σ a x) U) from rfl]
  simp only [eventually_bind,eventually_map]

theorem insert_base (U : Ultrafilter (V → X)) (P : Ultrafilter (I → X)) (σ : V → I ⊕ V)
    (hu : Mean U (InBase M)) (hp : Mean P (InBase M)) :
    Mean (InsertDraw U P σ) (InBase M) := by
  rw [inserted]
  unfold Mean at *
  apply hp.mono
  intro x hx
  apply hu.mono
  intro a ha v
  unfold Replace
  rw [Function.comp_apply]
  cases σ v with
  | inl i => exact hx i
  | inr i => exact ha i

theorem refresh_new [Finite V] [Finite I] (low : SingletonBounds K) (mem : K X D)
    (U : Ultrafilter (V → X)) (P : Ultrafilter (I → X)) (σ : V → I ⊕ V)
    (idem : ∀ (a : V → X) x y, Replace σ (Replace σ a x) y = Replace σ a y) :
    Refresh D (InsertDraw U P σ) P σ := by
  intro R hR
  rw [inserted,inserted]
  simp only [idem,mean_const]
  apply swap_mean low mem P U (R := fun x a => R (Replace σ a x))
  have hh : (fun t : I ⊕ V → X => R (Replace σ (t ∘ Sum.inr) (t ∘ Sum.inl))) =
      fun t => R (t ∘ σ) := by
    funext t
    have e : Sum.elim (t ∘ Sum.inl) (t ∘ Sum.inr) = t := by funext i; cases i <;> rfl
    rw [Replace,e]
  unfold BinaryOver
  rw [hh]
  exact over_pre hR σ

theorem refresh_old [Finite I] {U : Ultrafilter (V → X)} {Q : Ultrafilter (J → X)}
    {τ : V → J ⊕ V} (h : Refresh D U Q τ) (P : Ultrafilter (I → X)) (σ : V → I ⊕ V)
    (comm : ∀ (a : V → X) x y, Replace τ (Replace σ a x) y = Replace σ (Replace τ a y) x) :
    Refresh D (InsertDraw U P σ) Q τ := by
  intro R hR
  rw [inserted,inserted]
  apply mean_congr
  intro x
  simp only [comm]
  exact h _ (over_fix hR σ (a := x) fun _ => Set.mem_univ _)

def DoubleMap (σ : V → I ⊕ V) (τ : V → J ⊕ V) : V → (I ⊕ J) ⊕ V :=
  fun v => Sum.elim (fun j => Sum.inl (Sum.inr j))
    (fun t => Sum.map Sum.inl id (σ t)) (τ v)

theorem replace_twice (σ : V → I ⊕ V) (τ : V → J ⊕ V) (a : V → X) (x : I → X) (y : J → X) :
    Replace τ (Replace σ a x) y = Replace (DoubleMap σ τ) a (Sum.elim x y) := by
  funext v
  simp only [Replace,DoubleMap,Function.comp_apply]
  cases τ v with
  | inl => rfl
  | inr i =>
    simp only [Sum.elim_inr,Function.comp_apply]
    cases σ i <;> rfl

theorem refresh_pair [Finite I] [Finite J] [Finite V] (low : SingletonBounds K) (mem : K X D)
    {U : Ultrafilter (V → X)} {P : Ultrafilter (I → X)} {Q : Ultrafilter (J → X)}
    {σ : V → I ⊕ V} {τ : V → J ⊕ V} (h : Refresh D U P σ) (g : Refresh D U Q τ)
    (comm : ∀ (a : V → X) x y, Replace τ (Replace σ a x) y = Replace σ (Replace τ a y) x)
    (R : (V → X) → Prop) (hR : Over D Set.univ R) :
    Mean U R ↔ Mean U fun a => Mean P fun x => Mean Q fun y => R (Replace τ (Replace σ a x) y) := by
  let F : Ultrafilter (I ⊕ J → X) := P.bind fun x => Q.map (Sum.elim x)
  have merge (G : (I ⊕ J → X) → Prop) :
      Mean F G ↔ Mean P (fun x => Mean Q fun y => G (Sum.elim x y)) := by
    change (∀ᶠ t in Filter.bind (P : Filter (I → X)) (fun x => Filter.map (Sum.elim x) Q),
      G t) ↔ _
    simp only [eventually_bind,eventually_map,Mean]
  have step {A : Type} [Finite A] (ι : V → A ⊕ V) (W : Ultrafilter (A → X))
      (B : (V → X) → Prop) (hb : Over D Set.univ B) :
      Mean W (fun x => Mean U fun a => B (Replace ι a x)) ↔
      Mean U (fun a => Mean W fun x => B (Replace ι a x)) := by
    apply swap_mean low mem W U (R := fun x a => B (Replace ι a x)) (M := Set.univ)
    unfold BinaryOver
    have he (v : A ⊕ V → X) : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
      funext i
      cases i <;> rfl
    simp only [Replace,he]
    exact over_pre hb ι
  rw [h _ hR,← step σ P R hR]
  simp only [replace_twice σ τ]
  have finish := step (DoubleMap σ τ) F R hR
  rw [merge] at finish
  simp only [merge] at finish
  apply Iff.trans _ finish
  apply mean_congr
  intro x
  let B := fun a => R (Replace σ a x)
  have hb : Over D Set.univ B := over_fix hR σ (a := x) fun _ => Set.mem_univ _
  rw [g B hb,← step τ Q B hb]
  simp only [B,← comm,replace_twice σ τ]

end SparseFO
