module
public import SparseFO.RackPlotCodes

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {I A U B X : Type} [DecidableEq I]
    [Fintype I] [Encodable I] [Fintype A] [Encodable A]
    {F : Description L I A U B} (d : DescriptionWiring F) (h : WiredBounds L) (j : ℕ)

def plotPrice := Fintype.card I * tuplePrice (plotPrices d h) (plotCode A) j

theorem plot_price [Finite X] [Nontrivial X] (D : StructureOn L X)
    [Finite (QNode F.book D)] (mem : NumericalTheory h X D)
    (ok : Interp D (SortCheck F) Empty.elim) :
    (Nat.card (QNode F.book D):ℝ) ≤ plotPrice d h j * (1+Nat.card X:ℝ)^(1+tolerance j) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (QNode F.book D)
  let S := univ.image (QReal F.book D)
  let B := fun i : I => univ.filter (fun y : QNode F.book D => y.1 = i)
  let C := tuplePrice (plotPrices d h) (plotCode A) j
  have one (i : I) : ((B i).card:ℝ) ≤ C*(1+Nat.card X:ℝ)^(1+tolerance j) := by
    have q : plotFamily F (NumericalTheory h) _ (plotStructure F.book D) :=
      ⟨⟨X,inferInstance,D,mem,ok⟩,rfl⟩
    have u := tuple_price _ (plotCode A) (plot_prices d h) j
      (Fintype.card_pos_iff.mpr ⟨F.book.first⟩) _ q (fun _ => S) S (B i)
      (plot_disjoint _ i (fun _ e => (mem_filter.mp e).2))
    simpa only [S,card_image_of_injective _ (real_inj F.book D),card_univ,
      Nat.card_eq_fintype_card] using u
  have eq : univ.biUnion B = univ := by ext y; simp [B]
  have le := card_biUnion_le (s := univ) (t := B)
  rw [eq,card_univ] at le
  rw [Nat.card_eq_fintype_card]
  apply (Nat.cast_le.mpr le).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (fun i _ => one i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,plotPrice,Nat.cast_mul,mul_assoc]

variable [Fintype B]

def vertexPrice := Fintype.card (PortLabels B)*(plotPrice d h j + Fintype.card I+1)+3

theorem vertex_price [Finite X] (D : StructureOn L X)
    (mem : Nonempty X → NumericalTheory h X D)
    (ok : Nontrivial X → Interp D (SortCheck F) Empty.elim) :
    (Nat.card (Vertex B (QNode F.book D)):ℝ)+3 ≤
      vertexPrice d h j * (1+Nat.card X:ℝ)^(1+tolerance j) := by
  let _ := finite_host F D
  let _ : Finite (QNode F.book D) :=
    Finite.of_injective (Vertex.base (B := B)) (fun _ _ e => Vertex.base.inj e)
  let R := (1+Nat.card X:ℝ)^(1+tolerance j)
  have pos := (tolerance_range j).1
  have large : 1 ≤ R := Real.one_le_rpow (by simp) (by positivity)
  have base : (Nat.card (QNode F.book D):ℝ) ≤
      ((plotPrice d h j:ℝ)+Fintype.card I)*R := by
    rcases subsingleton_or_nontrivial X with tiny|rich
    · have l : Nat.card (QNode F.book D) ≤ Fintype.card I := by
        simpa only [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective _ (small_node F D)
      exact (Nat.cast_le.mpr l).trans ((le_add_of_nonneg_left (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) large))
    exact (plot_price d h j D (mem inferInstance) (ok rich)).trans
      (mul_le_mul_of_nonneg_right (by simp) (by linarith))
  have v := Nat.cast_le (α := ℝ) |>.mpr (port_card (B := B) (Y := QNode F.book D))
  rw [Nat.cast_mul,Nat.cast_add_one,Nat.card_eq_fintype_card (α := PortLabels B)] at v
  simp only [vertexPrice,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_one]
  rw [add_mul,mul_assoc,add_mul _ 1,one_mul]
  exact add_le_add (v.trans (mul_le_mul_of_nonneg_left (add_le_add base large) (by positivity)))
    (le_mul_of_one_le_right (by norm_num) large)

end SparseFO
