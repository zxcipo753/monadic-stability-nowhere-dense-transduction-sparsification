module
public import SparseFO.DependenceMatrices

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO

variable {X Y C : Type} {n : ℕ}

theorem owner_uniform (two : 2 ≤ n) (x : (Fin n → Prop) → Y) (y : Fin n → Y)
    (h : ∀ i j k l, (i j ↔ k l) → (x i = y j ↔ x k = y l)) :
    (∃ z, (∀ i, x i = z) ∧ ∀ j, y j = z) ∨ (∀ i j, x i ≠ y j) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  by_cases g : ∃ i j, x i = y j
  · obtain ⟨i,j,t⟩ := g
    let p := i j
    have e (l) : x (fun _ => p) = y l := (h i j _ l Iff.rfl).mp t
    let f := fun l : Fin n => if l = a then p else ¬ p
    have w : x f = x (fun _ => p) :=
      ((h i j f a (by simp [f,p])).mp t).trans (e a).symm
    refine .inl ⟨_,fun k => ?_,fun j => (e j).symm⟩
    by_cases r : k a ↔ p
    · exact ((h i j k a r.symm).mp t).trans (e a).symm
    have ne : b ≠ a := fun eq => (by simpa [a,b] using congrArg Fin.val eq : False)
    have u : f b ↔ k a := by simp only [f,ite_eq_right ne]; tauto
    exact ((h f b k a u).mp (w.trans (e b))).trans (e a).symm
  exact .inr (fun i j e => g ⟨i,j,e⟩)

theorem owner_board (n : ℕ) (two : 2 ≤ n) (C : Type) [Finite C] [Nonempty C] :
    ∃ D : Pattern, ∀ {X Y : Type} (R : X → X → Prop) (owner : X → Y)
    (a b : X → C), ShowsBits R (fun i j => D.bit i j = true) →
    ∃ x : (Fin n → Prop) → X, ∃ y : Fin n → X, (∀ i j, R (x i) (y j) ↔ i j) ∧
    (∃ s t, (∀ i, a (x i) = s) ∧ (∀ j, b (y j) = t)) ∧
    ((∃ z, (∀ i, owner (x i) = z) ∧ (∀ j, owner (y j) = z)) ∨
      ∀ i j, owner (x i) ≠ owner (y j)) := by
  let e := Fintype.equivFin (Fin n → Prop)
  let A : Pattern := ⟨_,n,fun i j => decide (e.symm i j)⟩
  obtain ⟨B,g⟩ := thin_shape A 1 1 Prop
  obtain ⟨D,h⟩ := plain_tags B C
  refine ⟨D,?_⟩
  rintro X Y R owner a b ⟨x,y,r⟩
  obtain ⟨p,s,t,l,u⟩ := h (a ∘ x) (b ∘ y)
  let f := x ∘ p.val.1
  let w := y ∘ p.val.2
  obtain ⟨q,z⟩ := g (fun i j => owner (f (i 0)) = owner (w (j 0)))
  refine ⟨f ∘ q.val.1 ∘ e,w ∘ q.val.2,?_,⟨s,t,fun i => l _,fun j => u _⟩,?_⟩
  · intro i j
    simp only [f,w,comp_apply,r,p.property.2,q.property.2]
    simp [A]
  apply owner_uniform two
  intro i j k l e'
  have one {T : Type} [Preorder T] (i : T) : StrictMono (fun _ : Fin 1 => i) :=
    fun _ _ p => (p.ne (Subsingleton.elim _ _)).elim
  apply iff_of_eq
  apply z _ _ _ _ (one (e i)) (one j) (one (e k)) (one l)
  funext _ _
  simp [IndexedBits,A,e']

end SparseFO
