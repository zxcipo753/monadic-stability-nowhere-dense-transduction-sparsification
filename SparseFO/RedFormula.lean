module
public import SparseFO.RedLocality

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {P V : Type}

theorem red_formula (d : ℕ) (p : RealFO L P V) :
    ∃ n, LocalRows (fun D M => RealSat D p M) d n := by
  induction p with
  | eq i j =>
    refine ⟨1,fun k => ⟨Prop ⊕ Fin k,inferInstance,?_⟩⟩
    intro B X _ F π r D _ M s h Y Z v a
    apply flat_rows r s h (a i) (a j) Eq
    intro x hx y hy z e
    have u : π y ≠ π x := fun t => outside_near r s hx hy (t.symm ▸ r.self _)
    exact ⟨iff_of_false (by grind) (by grind),iff_of_false (by grind) (by grind)⟩
  | mark j i =>
    refine ⟨1,fun _ => ⟨Prop,inferInstance,?_⟩⟩
    intro B X _ F π r D _ M s h Y Z v a
    exact side_unary (a i) (· ∈ M j)
  | @atom P V n j u =>
    refine ⟨1,fun k => ⟨Prop ⊕ Fin k,inferInstance,?_⟩⟩
    intro B X _ F π r D hD M s h Y Z v a
    simp only [RealSat]
    rcases hD n j with ⟨b,e⟩|⟨i,f,e⟩|⟨i,l,b,e⟩
    · exact ⟨fun _ => .inl True,fun _ _ _ _ => (e _).trans (e _).symm⟩
    · obtain ⟨g,t⟩ := side_unary (a (u i)) f
      exact ⟨Sum.inl ∘ g,fun x y z w =>
        (e _).trans ((t x y (Sum.inl.inj z) w).trans (e (v y w ∘ u)).symm)⟩
    simp only [e,comp_apply]
    apply flat_rows r s h (a (u i)) (a (u l)) (F b)
    intro x hx y hy z eq
    obtain ⟨t,g⟩ := r.flat _ _ (outside_near r s hx hy)
    exact ⟨t _ _ _ _ _ rfl rfl eq.symm rfl,g _ _ _ _ _ rfl rfl rfl eq.symm⟩
  | neg _ ih =>
    obtain ⟨n,g⟩ := ih
    refine ⟨n,fun k => ?_⟩
    obtain ⟨T,f,t⟩ := g k
    refine ⟨T,f,?_⟩
    intro B X _ F π r D hD M s h Y Z v a
    obtain ⟨u,b⟩ := t r D hD M s h v a
    exact ⟨u,fun x y e z => not_congr (b x y e z)⟩
  | conj _ _ ih jh =>
    obtain ⟨n,g⟩ := ih
    obtain ⟨m,u⟩ := jh
    refine ⟨max n m,fun k => ?_⟩
    obtain ⟨T,f,t⟩ := rows_weaken g (le_max_left n m) k
    obtain ⟨R,w,l⟩ := rows_weaken u (le_max_right n m) k
    refine ⟨T × R,inferInstance,?_⟩
    intro B X _ F π r D hD M s h Y Z v a
    obtain ⟨x,e⟩ := t r D hD M s h v a
    obtain ⟨y,b⟩ := l r D hD M s h v a
    exact ⟨fun i => (x i,y i),fun i j q z =>
      and_congr (e i j (congrArg Prod.fst q) z) (b i j (congrArg Prod.snd q) z)⟩
  | subst g f _ ih =>
    obtain ⟨n,u⟩ := ih
    refine ⟨n,fun k => ?_⟩
    obtain ⟨T,t,h⟩ := u k
    refine ⟨T,t,?_⟩
    intro B X _ F π r D hD M s z Y Z v a
    exact h r D hD (M ∘ g) s z (fun x y => v x y ∘ f) (fun i => a _)
  | @allOf P V I _ p ih =>
    let _ := Fintype.ofFinite I
    choose n h using ih
    refine ⟨univ.sup n,fun k => ?_⟩
    choose T f t using fun i => rows_weaken (h i) (le_sup (f := n) (mem_univ i)) k
    let _ : ∀ i, Finite (T i) := f
    refine ⟨∀ i, T i,inferInstance,?_⟩
    intro B X _ F π r D hD M s z Y Z v a
    choose x e using fun i => t i r D hD M s z v a
    exact ⟨fun j i => x i j,fun j l q b =>
      forall_congr' fun i => e i j l (congrFun q i) b⟩
  | @ex P V I _ p ih =>
    let _ := Fintype.ofFinite I
    obtain ⟨n,h⟩ := ih
    obtain ⟨m,u⟩ := local_vary h (univ.image Sum.inl)
    refine ⟨m,fun k => ?_⟩
    obtain ⟨T,f,t⟩ := u k
    refine ⟨T,f,?_⟩
    intro B X _ F π r D hD M s z Y Z v a
    let w := fun x y => Sum.elim (fun _ : I => (Classical.ofNonempty : X)) (v x y)
    have e (x y) : RealSat D (.ex p) M (v x y) ↔
        Vary (fun D M => RealSat D p M) (univ.image Sum.inl) D M (w x y) := by
      constructor
      · rintro ⟨b,g⟩
        refine ⟨Sum.elim b (v x y),?_,g⟩
        rintro (i|i) hi
        · exact (hi (mem_image_of_mem _ (mem_univ _))).elim
        rfl
      rintro ⟨b,hb,g⟩
      refine ⟨b ∘ Sum.inl,?_⟩
      rw [show Sum.elim (b ∘ Sum.inl) (v x y) = b by
        funext i; rcases i with i|i; rfl; exact (hb (.inr i) (by simp)).symm]
      exact g
    obtain ⟨g,b⟩ := t r D hD M s z w (by
      rintro (i|i)
      · exact Or.inr (Or.inr ⟨_,fun _ _ => rfl⟩)
      exact a i)
    exact ⟨g,fun x y h l => (e x l).trans ((b _ _ h l).trans (e y l).symm)⟩

end
end SparseFO
