module
public import SparseFO.Classes
public import SparseFO.Thinning

@[expose] public section
open Function Filter
open scoped Classical
namespace SparseFO

variable {X C : Type} {n c p : ℕ} {u : X → C}

abbrev PieceData (X : Type) (c n : ℕ) (T : Type) := (Fin n → Option (Fin c × X)) → T

noncomputable def PortionAt (u : X → C) (l : C) (a : Fin n → Fin c × X) :=
  fun i => if u (a i).2 = l then some (a i) else none

def PiecewiseTest (u : X → C) (H : (Fin n → Fin c × X) → Prop) :=
  ∃ (T : Type) (_ : Finite T) (d : C → PieceData X c n T),
    ∀ (a b : Fin n → Fin c × X) (e : Equiv.Perm C),
    (∀ l, d l (PortionAt u l a) = d (e l) (PortionAt u (e l) b)) → (H a ↔ H b)

variable {H G : (Fin n → Fin c × X) → Prop}

theorem piece_one (i : Fin n) (P : Fin c × X → Prop) :
    PiecewiseTest u (fun a => P (a i)) := by
  let d : PieceData X c n Prop := fun a => ∃ x, a i = some x ∧ P x
  have eq (a : Fin n → Fin c × X) : P (a i) ↔ ∃ l, d (PortionAt u l a) := by
    simp [d,PortionAt,-Prod.exists,and_assoc,eq_comm]
  refine ⟨Prop,inferInstance,fun _ => d,fun a b e h => (eq a).trans (Iff.trans ?_ (eq b).symm)⟩
  simp_rw [h]
  exact (e.surjective.exists (p := fun l => d (PortionAt u l b))).symm

theorem piece_two (i j : Fin n) (P : Fin c × X → Fin c × X → Prop) :
    PiecewiseTest u (fun a => u (a i).2 = u (a j).2 ∧ P (a i) (a j)) := by
  let d : PieceData X c n Prop := fun a => ∃ x y, a i = some x ∧ a j = some y ∧ P x y
  have eq (a : Fin n → Fin c × X) : u (a i).2 = u (a j).2 ∧ P (a i) (a j) ↔
      ∃ l, d (PortionAt u l a) := by
    simp [d,PortionAt,-Prod.exists,and_assoc,eq_comm]
  refine ⟨Prop,inferInstance,fun _ => d,fun a b e h => (eq a).trans (Iff.trans ?_ (eq b).symm)⟩
  simp_rw [h]
  exact (e.surjective.exists (p := fun l => d (PortionAt u l b))).symm

theorem piece_combine (h : PiecewiseTest u H) (g : PiecewiseTest u G) (F : Prop → Prop → Prop) :
    PiecewiseTest u (fun a => F (H a) (G a)) := by
  obtain ⟨T,_,d,f⟩ := h
  obtain ⟨S,_,e,l⟩ := g
  refine ⟨T × S,inferInstance,fun l a => (d l a,e l a),fun a b v w => ?_⟩
  dsimp only
  rw [f a b v (fun i => congrArg Prod.fst (w i)),l a b v (fun i => congrArg Prod.snd (w i))]

theorem piece_exists {H : (Fin (n+1) → Fin c × X) → Prop} (h : PiecewiseTest u H) :
    PiecewiseTest u (fun a => ∃ x, H (Fin.cons x a)) := by
  obtain ⟨T,_,d,f⟩ := h
  let D := fun (l : C) (a : Fin n → Option (Fin c × X)) =>
    {v | ∃ x : Fin c × X, u x.2 = l ∧ d l (Fin.cons (some x) a) = v}
  let F (l : C) (a : Fin n → Option (Fin c × X)) := (d l (Fin.cons none a),D l a)
  have ext (a b : Fin n → Fin c × X) (e : Equiv.Perm C)
      (eq : ∀ l, F l (PortionAt u l a) = F (e l) (PortionAt u (e l) b))
      (x : Fin c × X) (hx : H (Fin.cons x a)) : ∃ y, H (Fin.cons y b) := by
    have h := congrArg Prod.snd (eq (u x.2))
    have mem : d (u x.2) (Fin.cons (some x) (PortionAt u (u x.2) a)) ∈ D (u x.2) (PortionAt u (u x.2) a) :=
      ⟨x,rfl,rfl⟩
    change D _ _ = D _ _ at h
    rw [h] at mem
    obtain ⟨y,hy,ey⟩ := mem
    refine ⟨y,(f _ _ e ?_).mp hx⟩
    have add (l : C) (x : Fin c × X) (z : Fin n → Fin c × X) :
        PortionAt u l (Fin.cons x z) =
        Fin.cons (if u x.2 = l then some x else none) (PortionAt u l z) := by
      funext i; cases i using Fin.cases <;> simp [PortionAt]
    intro l
    rw [add,add,hy]
    by_cases t : u x.2 = l
    · subst l; simpa using ey.symm
    simp only [t,e.injective.ne t,↓reduceIte]
    exact congrArg Prod.fst (eq l)
  refine ⟨T × Set T,inferInstance,F,fun a b e eq =>
    ⟨fun ⟨x,hx⟩ => ext a b e eq x hx, fun ⟨y,hy⟩ => ext b a e.symm ?_ y hy⟩⟩
  intro l; simpa using (eq (e.symm l)).symm

end SparseFO
