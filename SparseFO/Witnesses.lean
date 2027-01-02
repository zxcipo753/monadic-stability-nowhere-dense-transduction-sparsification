module
public import SparseFO.Arrays
public import SparseFO.Separation

@[expose] public section
open Filter
namespace SparseFO

variable {L : ℕ → Type} {X I J V : Type} {D : StructureOn L X} {M : Set X}
  {K : Structures L} {a : I → X} {b : J → X} {n : ℕ}
  {P : Ultrafilter (I → X)} {Q : Ultrafilter (J → X)}
  {R : (I → X) → (J → X) → X → Prop}

def CellWitness (R : (I → X) → (J → X) → X → Prop) (i j : Fin n) (u : Cells I J n → X) :=
  ∃ z, ∀ k l, R (GetRow u k) (GetCol u l) z ↔ k = i ∧ l = j

theorem over_iff_const {S : (V → X) → Prop} (h : Over D M S) (e : Prop) :
    Over D M (fun v => S v ↔ e) := by
  by_cases he : e
  · simpa [he] using h
  simpa [he] using over_not h

theorem witness_formula (hr : TernaryOver D M R) (i j : Fin n) :
    Over D M (CellWitness R i j) := by
  let f := fun (u : Unit ⊕ Cells I J n → X) =>
    ∀ k l, R (GetRow (u ∘ Sum.inr) k) (GetCol (u ∘ Sum.inr) l) (u (.inl ())) ↔ k = i ∧ l = j
  have hf : Over D M f := by
    apply over_all
    intro k
    apply over_all
    intro l
    exact over_iff_const (over_pre hr (Sum.map id
      (Sum.map (fun x => (k,x)) (fun y => (l,y))))) _
  convert over_ex hf using 1
  funext u
  apply propext
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨fun _ => z,hz⟩
  · rintro ⟨v,hv⟩
    exact ⟨v (),hv⟩

theorem fixed_test (hr : TernaryOver D M R) (x : I → X) (y : J → X) (z : X)
    [Finite I] [Finite J] (k l : Fin n) :
    Over D Set.univ (fun u : Cells I J n → X => R (GetRow u k) (GetCol u l) z) ∧
    Over D Set.univ (fun u : Cells I J n → X => R x (GetCol u l) z) ∧
    Over D Set.univ (fun u : Cells I J n → X => R (GetRow u k) y z) := by
  let t := WithOne (Sum.elim x y) z
  have ht : InBase Set.univ t := fun _ => trivial
  let row : I → (Unit ⊕ (I ⊕ J)) ⊕ Cells I J n := fun i => .inr (.inl (k,i))
  let col : J → (Unit ⊕ (I ⊕ J)) ⊕ Cells I J n := fun j => .inr (.inr (l,j))
  refine ⟨over_fix (over_top hr) (Sum.elim (fun u : Unit => (Sum.inl (.inl u) : (Unit ⊕ (I ⊕ J)) ⊕ Cells I J n)) (Sum.elim row col)) ht,
    over_fix (over_top hr) (Sum.elim (fun u : Unit => (Sum.inl (.inl u) : (Unit ⊕ (I ⊕ J)) ⊕ Cells I J n))
      (Sum.elim (fun i : I => (Sum.inl (.inr (.inl i)) : (Unit ⊕ (I ⊕ J)) ⊕ Cells I J n)) col)) ht,
    over_fix (over_top hr) (Sum.elim (fun u : Unit => (Sum.inl (.inl u) : (Unit ⊕ (I ⊕ J)) ⊕ Cells I J n))
      (Sum.elim row (fun j : J => (Sum.inl (.inr (.inr j)) : (Unit ⊕ (I ⊕ J)) ⊕ Cells I J n)))) ht⟩

theorem grid_witnesses [Finite I] [Finite J] (low : SingletonBounds K) (mem : K X D)
    (hp : Traces D M a P) (hq : Traces D M b Q) (prod : ProductType D M a b P Q)
    {z : X} (hr : TernaryOver D M R) (iso : Isolates P Q a b z R) (n : ℕ) :
    ∃ u : Cells I J n → X, ∀ i j, CellWitness R i j u := by
  classical
  obtain ⟨U,base,law⟩ := grid_power low mem P Q hp.1 hq.1 (Finset.univ : Finset (Fin n))
  have pair (i j : Fin n) (S) (hs : Over D Set.univ S) :
      Mean U S ↔ Mean U fun u => Mean P fun x => Mean Q fun y => S (PutPair u i j x y) :=
    refresh_pair low mem (law i (Finset.mem_univ _)).1 (law j (Finset.mem_univ _)).2
      (cross_comm i j) S hs
  obtain ⟨hit,left,right,both⟩ := iso
  have avoid (k l : Fin n) : ∀ᶠ u in (U : Filter (Cells I J n → X)),
      ¬R (GetRow u k) (GetCol u l) z ∧ ¬R a (GetCol u l) z ∧ ¬R (GetRow u k) b z := by
    obtain ⟨d,e,f⟩ := fixed_test hr a b z k l
    simp only [eventually_and,Ultrafilter.eventually_not]
    refine ⟨?_,?_,?_⟩
    · intro h
      have p := (pair k l _ d).mp h
      simp only [put_row,put_col,↓reduceIte,mean_const] at p
      exact both p
    · intro h
      have p := (pair k l _ e).mp h
      simp only [put_col,↓reduceIte,mean_const] at p
      exact right p
    · intro h
      have p := (pair k l _ f).mp h
      simp only [put_row,↓reduceIte,mean_const] at p
      exact left p
  have one (i j : Fin n) : Mean U (CellWitness R i j) := by
    have h := witness_formula hr i j
    rw [pair i j _ (over_top h)]
    have all := eventually_all.mpr fun k => eventually_all.mpr fun l => avoid k l
    apply Filter.Eventually.mono (Filter.Eventually.and base all)
    rintro u ⟨inM,rest⟩
    apply (prod _ (put_definable inM h i j)).mp
    refine ⟨z,fun k l => ?_⟩
    rw [put_row,put_col]
    obtain ⟨f,g,d⟩ := rest k l
    by_cases e : k = i <;> by_cases t : l = j <;> simp [e,t] at f g d ⊢ <;> assumption
  exact Filter.Eventually.exists (eventually_all.mpr fun i => eventually_all.mpr fun j => one i j)

end SparseFO
