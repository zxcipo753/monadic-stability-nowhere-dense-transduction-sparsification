module
public import SparseFO.CompatibleOrders

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

structure CopyScheme (L J : ℕ → Type) (P : Type) (c : ℕ) where
  domain : Fin c → RealFO L P Unit
  rel : ∀ n, J n → (Fin n → Fin c) → RealFO L P (Fin n)

variable {L J : ℕ → Type} {P Q V X Y : Type} {c : ℕ}
  {D : StructureOn L X} {E : StructureOn J Y} {M : P → Finset X}
  {e : Y → Fin c × X} (T : CopyScheme L J P c)

structure ReadsCopy (D : StructureOn L X) (M : P → Finset X)
    (e : Y → Fin c × X) (E : StructureOn J Y) : Prop where
  inj : Injective e
  dom : ∀ i x, RealSat D (T.domain i) M (Point x) ↔ ∃ y, e y = (i,x)
  atom : ∀ n j v, RealSat D (T.rel n j (Prod.fst ∘ e ∘ v)) M (Prod.snd ∘ e ∘ v) ↔ E n j v

def ContainsCopy (A : Structures L) (H : Structures J) :=
  ∀ Y E, H Y E → ∃ X D, A X D ∧ ∃ M e, ReadsCopy T D M e E

def CopyImage (A : Structures L) : Structures J :=
  fun _ E => ∃ X D, A X D ∧ ∃ M e, ReadsCopy T D M e E

def CopyLift : {Q V : Type} → RealFO J Q V → (V → Fin c) → RealFO L (P ⊕ (Q × Fin c)) V
  | _,_,.eq i j,t => if t i = t j then .eq i j else .neg (.eq i i)
  | _,_,.mark q i,t => .mark (.inr (q,t i)) i
  | _,_,.atom j u,t => .subst Sum.inl u (T.rel _ j (t ∘ u))
  | _,_,.conj p q,t => .conj (CopyLift p t) (CopyLift q t)
  | _,_,.neg p,t => .neg (CopyLift p t)
  | _,_,@RealFO.allOf _ _ _ I _ p,t => .allOf (fun i : I => CopyLift (p i) t)
  | _,_,.subst a f p,t => .subst (Sum.map id (Prod.map a id)) f (CopyLift p (t ∘ f))
  | _,_,@RealFO.ex _ _ _ I _ p,t =>
    .neg (.allOf fun s : I → Fin c => .neg (.ex (I := I) (.conj
      (.allOf fun i => .subst Sum.inl (fun _ => .inl i) (T.domain (s i)))
      (CopyLift p (Sum.elim s t)))))

def LiftPalette (M : P → Finset X) (e : Y → Fin c × X) (N : Q → Finset Y) :
    P ⊕ (Q × Fin c) → Finset X :=
  Sum.elim M fun qt => ((N qt.1).filter fun y => (e y).1 = qt.2).image (Prod.snd ∘ e)

variable {T}

theorem lift_palette (h : ReadsCopy T D M e E) (N : Q → Finset Y) (i : Q) (y : Y) :
    (e y).2 ∈ LiftPalette M e N (.inr (i,(e y).1)) ↔ y ∈ N i := by
  constructor
  · intro g
    obtain ⟨z,t,u⟩ := mem_image.mp g
    obtain ⟨z',w⟩ := mem_filter.mp t
    exact h.inj (Prod.ext w u) ▸ z'
  exact fun g => mem_image_of_mem _ (mem_filter.mpr ⟨g,rfl⟩)

theorem copy_lift_truth (h : ReadsCopy T D M e E) (p : RealFO J Q V) (N : Q → Finset Y)
    (v : V → Y) : RealSat D (CopyLift T p (Prod.fst ∘ e ∘ v)) (LiftPalette M e N)
      (Prod.snd ∘ e ∘ v) ↔ RealSat E p N v := by
  induction p with
  | eq i j =>
    rw [CopyLift]
    split
    · rename_i g
      exact ⟨fun t => h.inj (Prod.ext g t),congrArg (Prod.snd ∘ e)⟩
    rename_i g
    exact iff_of_false (fun a => a rfl) (fun u => g (congrArg (Prod.fst ∘ e) u))
  | mark i j => exact lift_palette h N i (v j)
  | atom j a => exact h.atom _ j (v ∘ a)
  | neg _ ih => exact not_congr (ih _ _)
  | conj _ _ ih jh => exact and_congr (ih _ _) (jh _ _)
  | allOf _ ih => exact forall_congr' fun i => ih i _ _
  | subst a f p ih =>
    have eq : LiftPalette M e N ∘ Sum.map id (Prod.map a id) = LiftPalette M e (N ∘ a) := by
      funext i; cases i <;> rfl
    rw [CopyLift,RealSat,eq]
    exact ih _ _
  | @ex Q V I _ p ih =>
    have step (w : I → Y) :
        RealSat D (CopyLift T p (Sum.elim (Prod.fst ∘ e ∘ w) (Prod.fst ∘ e ∘ v)))
          (LiftPalette M e N) (Sum.elim (Prod.snd ∘ e ∘ w) (Prod.snd ∘ e ∘ v)) ↔
        RealSat E p N (Sum.elim w v) := by
      have eq {Z : Type} (g : Fin c × X → Z) :
          Sum.elim (g ∘ e ∘ w) (g ∘ e ∘ v) = g ∘ e ∘ Sum.elim w v := by
        funext i; cases i <;> rfl
      rw [eq,eq]
      exact ih _ _
    simp only [CopyLift,RealSat,not_forall,not_not]
    constructor
    · rintro ⟨s,x,g,t⟩
      choose w hw using fun i => (h.dom (s i) (x i)).mp (g i)
      have a : Prod.fst ∘ e ∘ w = s := funext fun i => congrArg Prod.fst (hw i)
      have b : Prod.snd ∘ e ∘ w = x := funext fun i => congrArg Prod.snd (hw i)
      exact ⟨w,(step w).mp (by rw [a,b]; exact t)⟩
    rintro ⟨w,t⟩
    exact ⟨_,_,fun i => (h.dom _ _).mpr ⟨w i,rfl⟩,(step w).mpr t⟩

theorem copy_dependent {A : Structures L} {H : Structures J} [Finite P] (pos : 0 < c)
    (dep : MonadicallyDependent A) (fin : ∀ X D, A X D → Finite X)
    (via : ContainsCopy T A H) : MonadicallyDependent H := by
  apply matrices_dependent
  intro Q _ p
  let _ : Nonempty (Fin c) := ⟨⟨0,pos⟩⟩
  let f := fun t : Fin c × Fin c =>
    CopyLift T p (Sum.elim (fun _ => t.1) (fun _ => t.2))
  have low (t) := dependent_matrices dep _ (f t)
  unfold MatrixBound at low
  choose d ban using low
  let n := univ.sup d
  let a := Fintype.equivFin (Fin n → Prop)
  let B : Pattern := ⟨_,n,fun i j => decide (a.symm i j)⟩
  obtain ⟨C,hC⟩ := plain_tags B (Fin c)
  by_contra none
  obtain ⟨Y,E,⟨g,_⟩,N,x,y,val⟩ := matrix_unbounded none (fun i j => C.bit i j = true)
  obtain ⟨X,D,m,M,e,r⟩ := via _ _ g
  obtain ⟨u,s,t,left,right⟩ := hC (fun i => (e (x i 0)).1) (fun j => (e (y j 0)).1)
  apply ban (s,t) X D ⟨m,fin _ _ m⟩ (LiftPalette M e N)
  apply shrink_shreds (d := n) _ (le_sup (f := d) (mem_univ _))
  refine ⟨fun i => Prod.snd ∘ e ∘ x (u.val.1 (a i)),fun j => Prod.snd ∘ e ∘ y (u.val.2 j),?_⟩
  intro i j
  let v := Sum.elim (x (u.val.1 (a i))) (y (u.val.2 j))
  have tag : Prod.fst ∘ e ∘ v = Sum.elim (fun _ => s) (fun _ => t) := by
    funext k; rcases k with k|k <;> rw [Subsingleton.elim k 0]
    · exact left _
    exact right _
  have w := copy_lift_truth r p N v
  rw [tag,show Prod.snd ∘ e ∘ v =
      Sum.elim (Prod.snd ∘ e ∘ x (u.val.1 (a i))) (Prod.snd ∘ e ∘ y (u.val.2 j))
      by funext k; cases k <;> rfl] at w
  refine w.trans ((val _ _).trans ?_)
  simp only [u.property.2]
  simp [B]

end
end SparseFO
