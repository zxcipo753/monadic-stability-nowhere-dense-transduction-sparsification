module
public import SparseFO.UnarySample
public import Mathlib.Data.Fintype.Pi

@[expose] public section
open Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} {A B : Finset X} {r p k : ℕ}

def MarkMatch (R : X → (Fin k → X) → Prop) (U : Fin k → Finset X)
    (I : Finset (Fin k)) (y : X) (v : Fin k → X) :=
  R y v ∧ ∀ i ∈ I, v i ∈ U i

def PickCodes (R : X → (Fin k → X) → Prop) (U : Fin k → Finset X)
    (I : Finset (Fin k)) (B : Finset X) :=
  ∀ y ∈ B, (∃ v, MarkMatch R U I y v) ∧
    ∀ v w, MarkMatch R U I y v → MarkMatch R U I y w → ∀ i ∈ I, v i = w i

theorem pick_positions (hr : 0 < r) (ha : A.card < r^p) (I : Finset (Fin k))
    (R : X → (Fin k → X) → Prop)
    (existsCode : ∀ y ∈ B, ∃ v, R y v) (dom : ∀ y ∈ B, ∀ v, R y v → ∀ i, v i ∈ A) :
    ∃ C ⊆ B, ∃ U, B.card ≤ (p*(6*r))^I.card*C.card ∧ PickCodes R U I C := by
  induction I using Finset.induction_on generalizing B R with
  | empty =>
    refine ⟨B,Subset.rfl,fun _ => ∅,by simp,fun y hy => ?_⟩
    obtain ⟨v,hv⟩ := existsCode y hy
    exact ⟨⟨v,hv,by simp⟩,by simp⟩
  | @insert i I fresh ih =>
    let T := fun y x => ∃ v, R y v ∧ v i = x
    have sizes (y) (hy : y ∈ B) : 0 < (A.filter (T y)).card ∧ (A.filter (T y)).card < r^p := by
      obtain ⟨v,hv⟩ := existsCode y hy
      exact ⟨card_pos.mpr ⟨v i,mem_filter.mpr ⟨dom y hy v hv i,v,hv,rfl⟩⟩,
        lt_of_le_of_lt (card_filter_le _ _) ha⟩
    obtain ⟨S,_,count⟩ := unary_sample hr sizes
    let D := Isolated T B S
    have db : D ⊆ B := filter_subset _ _
    let Q := fun y v => R y v ∧ v i ∈ S
    have valid (y) (hy : y ∈ D) : ∃ v, Q y v := by
      have one : (S.filter (T y)).card = 1 := (mem_filter.mp hy).2
      obtain ⟨x,hx⟩ := card_pos.mp (one.symm ▸ Nat.one_pos)
      obtain ⟨xs,v,hv,eq⟩ := mem_filter.mp hx
      exact ⟨v,hv,eq.symm ▸ xs⟩
    obtain ⟨C,cd,U,bound,good⟩ := ih Q valid (fun y m v hv => dom y (db m) v hv.1)
    let V := fun j => if j = i then S else U j
    have iff (y v) : MarkMatch R V (insert i I) y v ↔ MarkMatch Q U I y v := by
      have keep (j) (hj : j ∈ I) : V j = U j := ite_eq_right (fun (e : j = i) => fresh (e ▸ hj))
      constructor
      · rintro ⟨a,b⟩
        exact ⟨⟨a,by simpa [V] using b i (mem_insert_self _ _)⟩,fun j hj =>
          keep j hj ▸ b j (mem_insert_of_mem hj)⟩
      rintro ⟨⟨a,b⟩,c⟩
      refine ⟨a,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|m
      · simpa [V] using b
      rw [keep j m]
      exact c _ m
    refine ⟨C,cd.trans db,V,?_,?_⟩
    · rw [card_insert_of_notMem fresh,pow_succ',Nat.mul_assoc]
      exact count.trans (Nat.mul_le_mul_left _ bound)
    intro y hy
    obtain ⟨⟨v,hv⟩,uniq⟩ := good y hy
    refine ⟨⟨v,(iff y v).mpr hv⟩,?_⟩
    intro a b ma mb j hj
    have qa := (iff y a).mp ma
    have qb := (iff y b).mp mb
    rcases mem_insert.mp hj with rfl|m
    · have one : (S.filter (T y)).card = 1 := (mem_filter.mp (cd hy)).2
      exact card_le_one.mp one.le _ (mem_filter.mpr ⟨qa.1.2,a,qa.1.1,rfl⟩)
        _ (mem_filter.mpr ⟨qb.1.2,b,qb.1.1,rfl⟩)
    exact uniq _ _ qa qb j m

def SoleCode (R : X → (Fin k → X) → Prop) (U : Fin k → Finset X)
    (B : Finset X) (f : X → Fin k → X) :=
  ∀ y ∈ B, ∀ v, (R y v ∧ ∀ i, v i ∈ U i) ↔ v = f y

theorem sample_codes (hr : 0 < r) (ha : A.card < r^p) (R : X → (Fin k → X) → Prop)
    (existsCode : ∀ y ∈ B, ∃ v, R y v) (dom : ∀ y ∈ B, ∀ v, R y v → ∀ i, v i ∈ A) :
    ∃ C ⊆ B, ∃ U f, B.card ≤ (p*(6*r))^k*C.card ∧ SoleCode R U C f := by
  obtain ⟨C,sub,U,count,sel⟩ := pick_positions hr ha univ R existsCode dom
  have e (y) : ∃ v, y ∈ C → MarkMatch R U univ y v := by
    by_cases m : y ∈ C
    · obtain ⟨v,hv⟩ := (sel y m).1
      exact ⟨v,fun _ => hv⟩
    exact ⟨fun _ => y,fun a => (m a).elim⟩
  choose f hf using e
  refine ⟨C,sub,U,f,by simpa using count,?_⟩
  intro y hy v
  have eq : (R y v ∧ ∀ i, v i ∈ U i) ↔ MarkMatch R U univ y v := by simp [MarkMatch]
  rw [eq]
  exact ⟨fun m => funext fun i => (sel y hy).2 v (f y) m (hf y hy) i (mem_univ _),
    fun q => q.symm ▸ hf y hy⟩

def Cooccurs (C : Finset X) (f : X → Fin k → X) (x z : X) :=
  x ≠ z ∧ ∃ y ∈ C, ∃ i j, f y i = x ∧ f y j = z

theorem cooccurs_simple (C : Finset X) (f : X → Fin k → X) : Simple (Cooccurs C f) := by
  refine ⟨fun _ a => a.1 rfl,?_⟩
  rintro x z ⟨ne,y,hy,i,j,a,b⟩
  exact ⟨ne.symm,y,hy,j,i,b,a⟩

end
end SparseFO
