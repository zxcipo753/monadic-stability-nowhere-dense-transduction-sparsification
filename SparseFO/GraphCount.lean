module
public import SparseFO.BoxCodes
public import Mathlib.Data.Fintype.Perm

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} {E : X → X → Prop} {t n m : ℕ}

def Numberable (E : X → X → Prop) (n t : ℕ) :=
  ∃ p : X → ℕ, Injective p ∧ (∀ x, p x < n) ∧ AvoidBoxes t (TouchBox E p)

theorem number_degree (d : ℕ) (h : OrderedBase (DegreeGraphs d)) :
    ∃ t, ∀ (X : Type) [Fintype X] (E : X → X → Prop), Simple E → MaxDegree E d →
      Numberable E (Fintype.card X) t := by
  obtain ⟨K,g,u,b⟩ := h
  obtain ⟨k,t,l,q,w⟩ := ordered_grid_exclusion g.joint (OrdAtom true (.inl ()) (.inr ()))
    (fun _ : Unit => OrdAtom false (.inl ()) (.inr ()))
  refine ⟨(k*d+1)*t,?_⟩
  intro Y _ G s deg
  obtain ⟨O,p⟩ := u Y G ⟨inferInstance,s,deg⟩ s
  have o := (b _ _ _ p).2
  obtain ⟨f,i,r,m⟩ := number_line o
  have no : ¬ RichGrid O (AdjacencyColor G) k t :=
    w _ (OrderedData G O) ⟨G,O,p,rfl⟩ inferInstance o
  exact ⟨f,i,m,degree_boxes s deg l r (by omega) no⟩

theorem touch_widens (p : X → ℕ) (E : X → X → Prop) : Widens (TouchBox E p) := by
  rintro _ _ _ _ _ _ _ _ a b c d ⟨x,y,u,v,h⟩
  exact ⟨x,y,slice_mono a b u,slice_mono c d v,h⟩

theorem touch_recovers (p : X → ℕ) (i : Injective p) (E : X → X → Prop) (x y : X) :
    TouchBox E p (p x) (p x) (p y) (p y) ↔ E x y := by
  constructor
  · rintro ⟨a,b,l,r,g⟩
    rwa [i (le_antisymm l.2 l.1),i (le_antisymm r.2 r.1)] at g
  exact fun g => ⟨x,y,⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩,g⟩

abbrev TriplePerm (m : ℕ) := Fin 3 → Equiv.Perm (Fin m)
abbrev Shores (m : ℕ) := Fin m ⊕ Fin m

def PermUnion (u : TriplePerm m) : Shores m → Shores m → Prop
  | .inl x,.inr y => ∃ i, u i x = y
  | .inr y,.inl x => ∃ i, u i x = y
  | _,_ => False

theorem union_subcubic (u : TriplePerm m) : Simple (PermUnion u) ∧ MaxDegree (PermUnion u) 3 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro (x|y) <;> exact id
  · rintro (x|x) (y|y) <;> exact id
  rintro (x|y)
  · refine ⟨univ.image (fun i => Sum.inr (u i x)),card_image_le.trans (by simp),?_⟩
    rintro (z|z) g
    · exact False.elim g
    obtain ⟨i,rfl⟩ := g
    exact mem_image_of_mem (fun i => Sum.inr (u i x)) (mem_univ i)
  refine ⟨univ.image (fun i => Sum.inl ((u i).symm y)),card_image_le.trans (by simp),?_⟩
  rintro (z|z) g
  · obtain ⟨i,h⟩ := g
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Sum.inl ((u i).symm_apply_eq.mpr h.symm)⟩
  exact False.elim g

def ImagesAt (u : TriplePerm m) (x : Fin m) := univ.image (fun j => u j x)

theorem images_equal {u v : TriplePerm m} (e : PermUnion u = PermUnion v) (x : Fin m) :
    ImagesAt u x = ImagesAt v x := by
  ext y
  have q := congrFun (congrFun e (.inl x)) (.inr y)
  simpa [ImagesAt,PermUnion] using Iff.of_eq q

def IndexAt (s : Finset (Fin m)) (v : Fin m) :=
  if h : v ∈ s then (Fintype.equivFin ↥s ⟨v,h⟩).val else 0

def TripleMask (u : TriplePerm m) (x : Fin m) (i : Fin 3) : Fin 3 :=
  ⟨IndexAt (ImagesAt u x) (u i x),by
    have d : u i x ∈ ImagesAt u x := mem_image_of_mem (fun j => u j x) (mem_univ i)
    rw [IndexAt,dite_eq_left d]
    apply lt_of_lt_of_le (Fin.isLt _)
    rw [Fintype.card_coe]
    exact card_image_le.trans (by simp)⟩

theorem recover_triple {u v : TriplePerm m} (g : PermUnion u = PermUnion v)
    (e : TripleMask u = TripleMask v) : u = v := by
  funext i
  apply Equiv.ext
  intro x
  have a : u i x ∈ ImagesAt u x := mem_image_of_mem (fun j => u j x) (mem_univ i)
  have b : v i x ∈ ImagesAt v x := mem_image_of_mem (fun j => v j x) (mem_univ i)
  have q : IndexAt (ImagesAt u x) (u i x) = IndexAt (ImagesAt v x) (v i x) :=
    congrArg Fin.val (congrFun (congrFun e x) i)
  rw [images_equal g x] at a q
  simp only [IndexAt,a,b,↓reduceDIte] at q
  exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext q))

end
end SparseFO
