module
public import SparseFO.Witnesses

@[expose] public section
namespace SparseFO

variable {L : ℕ → Type} {X I J P : Type} {D : StructureOn L X} {M : Set X}
  {K : Structures L} {n : ℕ} {R : (I → X) → (J → X) → X → Prop}

theorem real_test_bound [Finite I] [Finite J] [Finite P] (low : SingletonBounds K)
    (f : RealFO L P (I ⊕ J)) : ∃ n, ∀ X D, K X D → ∀ m,
      ¬ Ladder (fun x y => RealSat D f m (Sum.elim x y)) n := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  let e := Fintype.equivFin I
  let d := Fintype.equivFin J
  let g := fun v : I ⊕ J => (Sum.inr (Sum.map e d v) :
    Empty ⊕ (Fin (Fintype.card I) ⊕ Fin (Fintype.card J)))
  obtain ⟨n,ban⟩ := tuple_bound_all low (RealFO.subst id g f)
  refine ⟨n,?_⟩
  rintro X D hD m ⟨a,b,h⟩
  apply ban X D hD m Empty.elim
  refine ⟨fun i => a i ∘ e.symm,fun j => b j ∘ d.symm,fun i j => ?_⟩
  have comp : Sum.elim (Empty.elim : Empty → X) (Sum.elim (a i ∘ e.symm) (b j ∘ d.symm)) ∘ g =
      Sum.elim (a i) (b j) := by
    funext v
    cases v <;> simp [g]
  unfold ParamTest
  rw [RealSat,comp]
  exact h i j

theorem mark_triangle (u : Cells I J n → X) (h : ∀ i j, CellWitness R i j u) :
    ∃ S : Finset X, Ladder (fun x y => ∃ z ∈ S, R x y z) n := by
  classical
  unfold CellWitness at h
  choose w hw using h
  let F := (Finset.univ : Finset (Fin n × Fin n)).filter fun t => t.1 ≤ t.2
  let S := F.image fun t => w t.1 t.2
  refine ⟨S,GetRow u,GetCol u,fun i j => ?_⟩
  constructor
  · rintro ⟨v,hv,rel⟩
    obtain ⟨⟨k,l⟩,hkl,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨rfl,rfl⟩ := (hw k l i j).mp rel
    exact (Finset.mem_filter.mp hkl).2
  intro ij
  exact ⟨w i j,Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,ij⟩,rfl⟩,(hw i j i j).mpr ⟨rfl,rfl⟩⟩

theorem no_cell_arrays [Finite I] [Finite J] (low : SingletonBounds K) (mem : K X D)
    (hr : TernaryOver D M R) (arrays : ∀ n, ∃ u : Cells I J n → X, ∀ i j, CellWitness R i j u) :
    False := by
  obtain ⟨A,_,f,m,_,ef⟩ := hr
  let g : RealFO L (Unit ⊕ A) (I ⊕ J) :=
    .ex (.conj (.mark (.inl ()) (.inl ())) (.subst Sum.inr id f))
  obtain ⟨n,ban⟩ := real_test_bound low g
  obtain ⟨u,hu⟩ := arrays n
  obtain ⟨S,hs⟩ := mark_triangle u hu
  let marks := Sum.elim (fun _ : Unit => S) m
  apply ban X D mem marks
  have eq : (fun x y => RealSat D g marks (Sum.elim x y)) = fun x y => ∃ z ∈ S, R x y z := by
    funext x y
    apply propext
    simp only [g,RealSat]
    constructor
    · rintro ⟨w,hw,hf⟩
      exact ⟨w (),hw,(ef (Sum.elim w (Sum.elim x y))).mp hf⟩
    rintro ⟨z,hz,hf⟩
    exact ⟨fun _ => z,hz,(ef (WithOne (Sum.elim x y) z)).mpr hf⟩
  rw [eq]
  exact hs

/-- The base is elementary by the existential witness criterion. All
independence assertions compare actual FO types to iterated limits. -/
theorem add_one_real [Finite I] [Finite J] (low : SingletonBounds K) (mem : K X D)
    (el : ElementaryBase D M) (a : I → X) (b : J → X) (z : X)
    (ind : IndependentOver D M a b) :
    IndependentOver D M (WithOne a z) b ∨ IndependentOver D M a (WithOne b z) := by
  classical
  obtain ⟨P,Q,hp,hq,prod⟩ := ind
  by_contra! h
  have fb : ¬ IndependentOver D M b (WithOne a z) :=
    fun good => h.1 (independent_symm low mem good)
  obtain ⟨R,hr,iso⟩ := isolate el hp hq z h.2 fb
  exact no_cell_arrays low mem hr (grid_witnesses low mem hp hq prod hr iso)

end SparseFO
