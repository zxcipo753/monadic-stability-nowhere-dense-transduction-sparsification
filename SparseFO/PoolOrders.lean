module
public import SparseFO.PoolMatrices
public import SparseFO.OrderedAssembly

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable (O : ∀ o, X o → X o → Prop)

def OrderSlot (k : ℕ) : PoolLang L k → PoolLang (LineLang L) k := Sum.map Sum.inl id

def JointPool (F : PoolData L X) : PoolData (LineLang L) X :=
  fun o k r v => match r with
    | .inl (.inl a) => F o k (.inl a) v
    | .inl (.inr b) => ∃ a, Sum.inl ∘ a = v ∧ O o (a b.1) (a b.2)
    | .inr b => F o k (.inr b) v

theorem joint_slot (D : PoolData L X) (o k r v) :
    JointPool O D o k (OrderSlot k r) v ↔ D o k r v := by cases r <;> rfl

theorem order_test {R : ∀ o, (I → UniverseAt (X o)) → Prop} (h : FamilyTest D R) :
    FamilyTest (JointPool O D) R := by
  obtain ⟨p,e⟩ := h
  exact ⟨RenameRel OrderSlot p,fun o v =>
    (rename_rel (joint_slot O D o) p _ v).trans (e o v)⟩

def WithOrder (G : RawLayer D n I) : RawLayer (JointPool O D) n I where
  live := G.live
  slot := G.slot
  small := G.small
  dom := order_test O G.dom
  ker := order_test O G.ker

theorem joint_add [Fintype I] (G : RawLayer D n I) :
    JointPool O (AddPool G) = AddPool (WithOrder O G) := by
  funext o k r v
  rcases r with (_|_)|_|⟨i,l,f⟩ <;> rfl

theorem joint_base (A : ∀ o, StructureOn L (X o)) :
    JointPool O (BaseData A) = BaseData (fun o => LineData (A o) (O o)) := by
  funext o k r v
  rcases r with (_|_)|_ <;> rfl

variable [∀ k, Countable (L k)]

theorem joint_step (job : PoolJob) (d : Ready (JointPool O D) n) :
    JointPool O (PoolStep job n D) = JointPool O D ∨
      ∃ (B : Type) (_ : Fintype B) (G : RawLayer (JointPool O D) n B),
        JointPool O (PoolStep job n D) = AddPool G ∧ LayerAllowed (PoolLayer G) := by
  rcases job with ⟨k,t,i,l⟩|⟨s,i⟩ <;> rw [PoolStep] <;> split
  · next h =>
      refine .inr ⟨_,_,_,joint_add O (ListLayer h),?_⟩
      apply layer_fits _ (pool_language _ d) h.1 h.2.1
      intro o u sz a b ha hb e
      exact congrArg (FreshSlot n) ((row_slot D _ o (h.2.2.2.1 o) a b).mpr
        (h.2.2.2.2 o u sz a b ha hb e))
  · exact .inl rfl
  · next h =>
      exact .inr ⟨_,_,_,joint_add O (PairLayer h),layer_pair _ (pool_language _ d) s h.2⟩
  exact .inl rfl

end
end SparseFO
