module
public import SparseFO.TwoNeighbors

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {X : Type} {E : X → X → Prop} {k r n : ℕ} {T : OrderFamily}

def DegreeGraphs (k : ℕ) : BaseFamily := fun X E => Finite X ∧ Simple E ∧ MaxDegree E k

theorem degree_ball (d : MaxDegree E k) (x : X) (m : ℕ) :
    ∃ S : Finset X, S.card ≤ (k+1)^m ∧
      ∀ (A : X → Prop) y, Within E A x m y → y ∈ S := by
  choose f h g using d
  induction m with
  | zero => exact ⟨{x},by simp,fun _ _ w => mem_singleton.mpr w.2.symm⟩
  | succ m ih =>
    obtain ⟨S,t,u⟩ := ih
    refine ⟨S.biUnion (fun y => insert y (f y)),?_,?_⟩
    · apply le_trans card_biUnion_le
      apply le_trans (sum_le_sum (fun y _ => le_trans (card_insert_le y (f y))
        (Nat.add_le_add_right (h y) 1)))
      simpa [pow_succ] using Nat.mul_le_mul_right (k+1) t
    rintro A y (w|⟨_,z,w,e⟩)
    · exact mem_biUnion.mpr ⟨y,u A _ w,mem_insert_self _ _⟩
    exact mem_biUnion.mpr ⟨z,u A _ w,mem_insert_of_mem (g _ _ e)⟩

theorem degree_sparse (k : ℕ) : NowhereDense (DegreeGraphs k) := by
  intro r
  refine ⟨(k+1)^(r+1)+1,?_⟩
  rintro X E ⟨_,_,d⟩ ⟨A,c,cen,dis,w,t⟩
  obtain ⟨s,h,m⟩ := degree_ball d (c 0) (r+1)
  have each (i) : ∃ x ∈ s, A i x := by
    by_cases z : 0 = i
    · subst i; exact ⟨_,m _ _ (.inl (w _ _ (cen 0))),cen 0⟩
    obtain ⟨x,y,a,b,g⟩ := t 0 i z
    have path : Within E (fun _ => True) (c 0) r x :=
      within_mono (w _ _ a) (fun _ _ => trivial)
    exact ⟨y,m (fun _ => True) _ (.inr ⟨trivial,x,path,g⟩),b⟩
  choose f a b using each
  have inj : Injective (fun i => (⟨f i,a i⟩ : ↥s)) := fun i j e =>
    dis i j _ (b i) ((show f i = f j from congrArg Subtype.val e).symm ▸ b j)
  have t := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_coe] at t
  omega

def TwoOrdered : GraphOrderClass := fun X E O => DegreeGraphs 2 X E ∧ StrictLine O ∧
    TwinWidthLE (WithLine (PlainTable E) O) 2

theorem two_ordered : OrderedBase (DegreeGraphs 2) := by
  refine ⟨TwoOrdered,⟨fun _ _ _ h => h.1.1,fun _ _ _ h => h.1.2.1,?_,?_⟩,?_,
    fun _ _ _ h => ⟨h.1,h.2.1⟩⟩
  · intro X E O h
    have o := h.2.1
    refine ⟨o.1,fun a b => o.2.1 _ _ _ a b,?_⟩
    intro x y z _ _
    by_cases e : x = y
    · exact .inr (.inl e)
    exact (o.2.2 _ _ e).imp id Or.inr
  · apply width_dependent (d := 2)
    rintro X _ ⟨E,O,h,rfl⟩
    refine ⟨_,_,?_,h.2.2⟩
    rintro n ⟨(_|_),i,j⟩
    · exact .inr (.inr ⟨i,j,some (),fun _ => Iff.rfl⟩)
    exact .inr (.inr ⟨i,j,none,fun _ => Iff.rfl⟩)
  intro X _ E g s
  obtain ⟨O,h,w⟩ := compatible_line (two_neighbor_width s g.2.2)
  exact ⟨O,g,h,w⟩

theorem degree_two_covers (her : HereditaryOrder T) (t : Tall T) :
    TreeCover T (PrivateRelations (DegreeGraphs 2)) ∧ TreeCover T (PrivateGraphs (DegreeGraphs 2)) :=
  concatenated_covers (degree_sparse _) her t two_ordered

end
end SparseFO
