module
public import SparseFO.OrderedAssembly
public import SparseFO.FamilyTests

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L J : ℕ → Type} (C : TreeFamily L)

structure HostIndex (C : TreeFamily L) where
  carrier : Type
  data : StructureOn L carrier
  order : carrier → carrier → Prop
  ne : Nonempty carrier
  mem : C carrier data order ∨ (Subsingleton carrier ∧ ForestOrder order)

attribute [instance] HostIndex.ne

def HostJoint (o : HostIndex C) := LineData o.data o.order

theorem host_bounds (low : SingletonBounds (PlainFamily C)) :
    SingletonBounds (RealFamily (fun o : HostIndex C => o.data)) := by
  intro P _ p
  obtain ⟨n,h⟩ := low P p
  refine ⟨n+2,?_⟩
  rintro _ _ ⟨o,e⟩ M bad
  cases e
  rcases o.mem with a|⟨s,_⟩
  · exact bound_lift h (by omega) ⟨o.order,a⟩ M bad
  obtain ⟨a,b,g⟩ := ladder_smaller (show 2 ≤ n+2 by omega) bad
  exact (show (0 : Fin 2) ≠ 1 by decide) (ladder_injective g (Subsingleton.elim _ _))

theorem host_matrices (cond : ∀ X D O, C X D O → Finite X ∧ ForestOrder O)
    (dep : MonadicallyDependent (JointFamily C)) :
    MatrixLow (RealFamily (HostJoint C)) 1 1 := by
  intro P _ p
  obtain ⟨n,h⟩ := dependent_matrices dep P p
  refine ⟨n+1,?_⟩
  rintro _ _ ⟨o,e⟩ M bad
  cases e
  rcases o.mem with a|⟨s,_⟩
  · exact h _ _ ⟨⟨_,_,a,rfl⟩,(cond _ _ _ a).1⟩ M (shrink_shreds bad (Nat.le_succ n))
  obtain ⟨a,b,g⟩ := bad
  have eq : a (fun _ => True) = a (fun _ => False) := Subsingleton.elim _ _
  have t := (g (fun _ => True) 0).mpr trivial
  rw [eq] at t
  exact (g _ _).mp t

def SelectInput (L : ℕ → Type) : CopyScheme (LineLang L) (LineLang L) Unit 1 where
  domain _ := .mark () ()
  rel _ r _ := .atom r id

theorem select_host (cond : ∀ X D O, C X D O → Finite X ∧ ForestOrder O) :
    ContainsCopy (SelectInput L) (RealFamily (HostJoint C)) (JointFamily C) := by
  rintro X _ ⟨D,O,k,rfl⟩
  let _ := (cond _ _ _ k).1
  by_cases h : Nonempty X
  · let o : HostIndex C := ⟨X,D,O,h,.inl k⟩
    let _ := Fintype.ofFinite X
    refine ⟨_,_,family_mem _ o,fun _ => univ,fun x => (0,x),fun _ _ e => congrArg Prod.snd e,
      fun i x => iff_of_true (mem_univ _) ⟨x,Prod.ext (Subsingleton.elim _ _) rfl⟩,?_⟩
    exact fun _ _ _ => Iff.rfl
  let E : StructureOn L Unit := fun n r _ => ∃ v, D n r v
  let o : HostIndex C := ⟨Unit,E,fun _ _ => False,inferInstance,
    .inr ⟨inferInstance,fun _ => id,fun f _ => f,fun f _ => f.elim⟩⟩
  let f : X → Fin 1 × Unit := fun _ => (0,())
  refine ⟨_,_,family_mem _ o,fun _ => ∅,f,fun x => (h ⟨x⟩).elim,
    fun _ _ => iff_of_false (notMem_empty _) (fun ⟨x,_⟩ => h ⟨x⟩),?_⟩
  rintro n (r|⟨i,l⟩) v
  · exact ⟨fun ⟨w,t⟩ => (show w = v from funext fun i => (h ⟨v i⟩).elim) ▸ t,fun t => ⟨v,t⟩⟩
  exact (h ⟨v i⟩).elim

end
end SparseFO
