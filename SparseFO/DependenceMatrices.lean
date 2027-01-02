module
public import SparseFO.MatrixTuples
public import SparseFO.CopyLadders

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
variable {X P : Type} {L : ℕ → Type} {K : Structures L} {n : ℕ}

def FiniteInputs (K : Structures L) : Structures L := fun X D => K X D ∧ Finite X

def SharedColumn (f : BlockFO L P 1 1) : RealFO L (Unit ⊕ P) Bool :=
  .conj (.neg (.eq false true)) (.ex (I := Unit)
    (.conj (.mark (.inl ()) (.inl ()))
    (.allOf (fun i : Bool => .subst Sum.inr
      (Sum.elim (fun _ => .inr i) (fun _ => .inl ())) f))))

theorem read_shared (D : StructureOn L X) (m : P → Finset X) (f : BlockFO L P 1 1)
    (S : Finset X) (x y : Fin 1 → X) :
    ReadEdge D (SharedColumn f) (Sum.elim (fun _ => S) m) (x 0) (y 0) ↔
    x 0 ≠ y 0 ∧ ∃ z ∈ S, Evaluate D f m x (fun _ => z) ∧ Evaluate D f m y (fun _ => z) := by
  have eq (z : Unit → X) (i : Bool) :
      Sum.elim z (EndPair (x 0) (y 0)) ∘
        (Sum.elim (fun _ : Fin 1 => .inr i) (fun _ : Fin 1 => .inl ())) =
      Sum.elim (if i then y else x) (fun _ => z ()) := by
    funext j
    rcases j with j|j <;> rw [Subsingleton.elim j 0] <;> cases i <;> rfl
  simp only [ReadEdge,SharedColumn,RealSat,eq,Sum.elim_inl]
  constructor
  · rintro ⟨h,z,m',p⟩
    exact ⟨h,z (),m',p false,p true⟩
  rintro ⟨h,z,m',a,b⟩
  exact ⟨h,Point z,m',by rintro (_|_); exact a; exact b⟩

theorem dependent_matrices (dep : MonadicallyDependent K) :
    MatrixLow (FiniteInputs K) 1 1 := by
  intro P _ f
  obtain ⟨n,G,s,no⟩ := one_copy_dependent dep _ (SharedColumn f)
  by_contra h
  obtain ⟨X,D,⟨k,fin⟩,M,a,b,t⟩ := matrix_unbounded h
    (fun i (q : Fin n × Fin n) => i = q.1 ∨ i = q.2)
  let S := (univ.filter fun q : Fin n × Fin n => G q.1 q.2).image (fun q => b q 0)
  let x := fun i => a i 0
  have inj : Injective x := by
    intro i j e
    have eq : a i = a j := funext fun u => by rw [Subsingleton.elim u 0]; exact e
    have p := (t i (i,i)).mpr (.inl rfl)
    rw [eq] at p
    exact ((t j (i,i)).mp p).elim Eq.symm Eq.symm
  apply no
  refine ⟨X,fin,D,k,Sum.elim (fun _ => S) M,x,inj,fun i j => ?_⟩
  have read (i q) : Evaluate D f M (a i) (fun _ => b q 0) ↔ i = q.1 ∨ i = q.2 := by
    rw [show (fun _ : Fin 1 => b q 0) = b q from funext fun z => congrArg (b q) (Subsingleton.elim _ _)]
    exact t _ _
  rw [show x i = a i 0 from rfl,show x j = a j 0 from rfl,read_shared]
  constructor
  · rintro ⟨ne,z,hz,p,q⟩
    obtain ⟨⟨u,v⟩,e,rfl⟩ := mem_image.mp hz
    have edge : G u v := (mem_filter.mp e).2
    rcases (read _ _).mp p with rfl|rfl <;> rcases (read _ _).mp q with rfl|rfl
    · exact (ne rfl).elim
    · exact edge
    · exact s.2 _ _ edge
    exact (ne rfl).elim
  intro edge
  exact ⟨fun e => s.1 j (inj e ▸ edge),b (i,j) 0,
    mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,edge⟩,rfl⟩,
    (read _ _).mpr (.inl rfl),(read _ _).mpr (.inr rfl)⟩

theorem plain_tags (B : Pattern) (C : Type) [Finite C] [Nonempty C] :
    ∃ D : Pattern, ∀ (x : Fin D.l → C) (y : Fin D.r → C),
    ∃ p : BipCopy B D, ∃ s t, (∀ i, x (p.val.1 i) = s) ∧ ∀ j, y (p.val.2 j) = t := by
  obtain ⟨E,f⟩ := thin_shape B 1 0 C
  obtain ⟨D,g⟩ := thin_shape E 0 1 C
  refine ⟨D,fun x y => ?_⟩
  obtain ⟨p,h⟩ := g (fun _ v => y (v 0))
  obtain ⟨q,k⟩ := f (fun u _ => x (p.val.1 (u 0)))
  have one {d} (i : Fin d) : StrictMono (fun _ : Fin 1 => i) :=
    fun _ _ e => (e.ne (Subsingleton.elim _ _)).elim
  have zero {d} : StrictMono (Fin.elim0 : Fin 0 → Fin d) := fun i => i.elim0
  have const {V : Type} (v : V → C) (e : ∀ i j, v i = v j) : ∃ c, ∀ i, v i = c := by
    by_cases n : Nonempty V
    · exact ⟨_,fun i => e i n.some⟩
    exact ⟨Classical.ofNonempty,fun i => (n ⟨i⟩).elim⟩
  obtain ⟨s,a⟩ := const (x ∘ p.val.1 ∘ q.val.1) (fun i j =>
    k _ _ _ _ (one i) zero (one j) zero (by funext _ z; exact z.elim0))
  obtain ⟨t,b⟩ := const (y ∘ p.val.2) (fun i j =>
    h _ _ _ _ zero (one i) zero (one j) (by funext z; exact z.elim0))
  exact ⟨Follow p q,s,t,a,fun j => b _⟩

def CrossGraph (D : Pattern) : Fin D.l ⊕ Fin D.r → Fin D.l ⊕ Fin D.r → Prop
  | .inl i,.inr j | .inr j,.inl i => D.bit i j = true
  | _,_ => False

theorem matrices_dependent (low : MatrixLow (FiniteInputs K) 1 1) : MonadicallyDependent K := by
  intro c pos P _ T
  let _ : Nonempty (Fin c) := ⟨⟨0,pos⟩⟩
  have h (t) := low P (SchemeTest T t)
  unfold MatrixBound at h
  choose d ban using h
  let n := univ.sup d
  let a := Fintype.equivFin (Fin n → Prop)
  let B : Pattern := ⟨_,n,fun i j => decide (a.symm i j)⟩
  obtain ⟨D,hD⟩ := plain_tags B (Fin c)
  let e := Fintype.equivFin (Fin D.l ⊕ Fin D.r)
  let G := fun i j => CrossGraph D (e.symm i) (e.symm j)
  refine ⟨_,G,⟨?_,?_⟩,?_⟩
  · intro x; unfold G; cases e.symm x <;> exact id
  · intro x y; unfold G; cases e.symm x <;> cases e.symm y <;> exact id
  rintro ⟨X,fin,F,k,m,f,t⟩
  let x := fun i => (f (e (.inl i))).val
  let y := fun j => (f (e (.inr j))).val
  obtain ⟨p,s,u,hs,hu⟩ := hD (fun i => (x i).1) (fun j => (y j).1)
  apply ban (s,u) X F ⟨k,fin⟩ m
  apply shrink_shreds (d := n) _ (le_sup (f := d) (mem_univ _))
  refine ⟨fun i _ => (x (p.val.1 (a i))).2,fun j _ => (y (p.val.2 j)).2,fun i j => ?_⟩
  refine (scheme_test T F m (s,u) _ _).trans ?_
  dsimp only
  rw [← hs (a i),← hu j,Prod.mk.eta,Prod.mk.eta]
  apply (t _ _).trans
  simp only [G,Equiv.symm_apply_apply,CrossGraph,p.property.2]
  simp [B]

end SparseFO
