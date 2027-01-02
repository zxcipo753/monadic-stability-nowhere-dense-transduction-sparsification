module
public import SparseFO.Patterns
public import SparseFO.GraphSchemes
public import SparseFO.MarkedSorts

@[expose] public section
open Function Finset Filter
open scoped Classical
namespace SparseFO
variable {X Y I J P : Type} {L : ℕ → Type} {K : Structures L} {n m d : ℕ}

def ShowsBits (R : X → Y → Prop) (t : I → J → Prop) :=
  ∃ a : I → X, ∃ b : J → Y, ∀ i j, R (a i) (b j) ↔ t i j

def Shreds (R : X → Y → Prop) (n : ℕ) :=
  ShowsBits R (fun i : Fin n → Prop => i)

theorem from_shreds {R : X → Y → Prop} (h : Shreds R d)
    (t : I → J → Prop) (g : J → Fin d) (inj : Injective g) : ShowsBits R t := by
  obtain ⟨x,y,e⟩ := h
  refine ⟨fun i => x (fun u => ∃ j, g j = u ∧ t i j),y ∘ g,fun i j => (e _ _).trans ?_⟩
  exact ⟨fun ⟨k,u,v⟩ => inj u ▸ v,fun v => ⟨j,rfl,v⟩⟩

theorem shrink_shreds {R : X → Y → Prop} (h : Shreds R d) (le : n ≤ d) : Shreds R n :=
  from_shreds h _ (Fin.castLE le) (fun _ _ e => Fin.ext (congrArg (@Fin.val d) e))

def MatrixBound (K : Structures L) (f : BlockFO L P n m) :=
  ∃ d, ∀ X D, K X D → ∀ M, ¬ Shreds (Evaluate D f M) d

def MatrixLow (K : Structures L) (n m : ℕ) :=
  ∀ P : Type, [Finite P] → ∀ f : BlockFO L P n m, MatrixBound K f

theorem matrix_unbounded {f : BlockFO L P n m} (h : ¬ MatrixBound K f)
    [Finite J] (t : I → J → Prop) :
    ∃ X D, K X D ∧ ∃ M, ShowsBits (Evaluate D f M) t := by
  unfold MatrixBound at h
  push Not at h
  let _ := Fintype.ofFinite J
  obtain ⟨X,D,k,M,g⟩ := h (Fintype.card J)
  exact ⟨X,D,k,M,from_shreds g _ _ (Fintype.equivFin J).injective⟩

theorem matrix_flip (b : MatrixLow K m n) : MatrixLow K n m := by
  intro P _ f
  obtain ⟨d,t⟩ := b P (.subst id Sum.swap f)
  by_contra h
  obtain ⟨X,D,k,M,x,y,e⟩ := matrix_unbounded h (fun i (j : Fin d → Prop) => j i)
  refine t X D k M ⟨y,x,fun j i => ?_⟩
  have eq : Sum.elim (y j) (x i) ∘ Sum.swap = Sum.elim (x i) (y j) := by
    funext u; cases u <;> rfl
  unfold Evaluate
  rw [RealSat,eq,comp_id]
  exact e i j

def IndexedBits (B : Pattern) (u : Fin n → Fin B.l) (v : Fin m → Fin B.r) :=
  fun i j => B.bit (u i) (v j)

/-- The finite pattern theorem applied to all bit choices of a given shape. -/
theorem thin_shape (B : Pattern) (n m : ℕ) (C : Type) [Finite C] :
    ∃ D : Pattern, ∀ c : (Fin n → Fin D.l) → (Fin m → Fin D.r) → C,
    ∃ p : BipCopy B D, ∀ u v u' v', StrictMono u → StrictMono v →
      StrictMono u' → StrictMono v' → IndexedBits B u v = IndexedBits B u' v' →
      c (p.val.1 ∘ u) (p.val.2 ∘ v) = c (p.val.1 ∘ u') (p.val.2 ∘ v') := by
  let e := (Fintype.equivFin (Fin n → Fin m → Bool)).symm
  let A := fun i => Pattern.mk n m (e i)
  obtain ⟨D,h⟩ := simultaneous_patterns B _ A (fun _ => C)
  refine ⟨D,fun c => ?_⟩
  obtain ⟨p,g⟩ := h (fun _ x => c x.val.1 x.val.2)
  refine ⟨p,fun u v w z a b d f eq => ?_⟩
  obtain ⟨i,t⟩ := e.surjective (IndexedBits B u v)
  exact g i ⟨(u,v),⟨a,b⟩,fun j k => congrFun (congrFun t.symm j) k⟩
    ⟨(w,z),⟨d,f⟩,fun j k => congrFun (congrFun (t.trans eq).symm j) k⟩

noncomputable abbrev FinitePattern (r : I → J → Prop) [Fintype I] [Fintype J]
    [LinearOrder I] [LinearOrder J] : Pattern :=
  ⟨_,_,fun i j => decide (r ((Fintype.orderIsoFinOfCardEq I rfl) i)
    ((Fintype.orderIsoFinOfCardEq J rfl) j))⟩

theorem thin_entries [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    (r : I → J → Prop) (n m : ℕ) (C : Type) [Finite C] :
    ∃ D : Pattern, ∀ c : (Fin n → Fin D.l) → (Fin m → Fin D.r) → C,
    ∃ (a : I → Fin D.l) (b : J → Fin D.r), StrictMono a ∧ StrictMono b ∧
    (∀ i j, D.bit (a i) (b j) = true ↔ r i j) ∧
    ∀ u v u' v', StrictMono u → StrictMono v → StrictMono u' → StrictMono v' →
      (∀ i j, r (u i) (v j) ↔ r (u' i) (v' j)) →
      c (a ∘ u) (b ∘ v) = c (a ∘ u') (b ∘ v') := by
  let e := (Fintype.orderIsoFinOfCardEq I rfl).symm
  let f := (Fintype.orderIsoFinOfCardEq J rfl).symm
  obtain ⟨D,h⟩ := thin_shape (FinitePattern r) n m C
  refine ⟨D,fun c => ?_⟩
  obtain ⟨p,g⟩ := h c
  refine ⟨p.val.1 ∘ e,p.val.2 ∘ f,p.property.1.1.comp e.strictMono,
    p.property.1.2.comp f.strictMono,fun i j => ?_,fun u v w z a b d k t => ?_⟩
  · rw [comp_apply,comp_apply,p.property.2]
    simp [e,f]
  apply g _ _ _ _ (e.strictMono.comp a) (f.strictMono.comp b)
    (e.strictMono.comp d) (f.strictMono.comp k)
  funext i j
  simpa [IndexedBits,FinitePattern,e,f] using t i j

end SparseFO
