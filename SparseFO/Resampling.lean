module
public import SparseFO.Diffuse

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X Y I J : Type} {D : StructureOn L X} {M : Set X}
  {E : StructureOn L Y} {x : I → X} {i j h : I} {P : Ultrafilter (I → X)}
  {Q : Ultrafilter (J → X)}

theorem independent_draws [Nonempty X] (D : StructureOn L X)
    (P : Ultrafilter (I → X)) (Q : Ultrafilter (J → X)) (i : I) (j : J)
    (f : ∀ z, ¬ Mean P (fun v => v i = z)) (g : ∀ z, ¬ Mean Q (fun v => v j = z)) :
    let U := TwoMean P Q
    SeparateAt (PowerModel D U) (DiagonalAt U '' Set.univ)
      (LiftBlock U Prod.fst i) (LiftBlock U Prod.snd j) := by
  let U := TwoMean P Q
  have ind := power_joint (D := D) (M := Set.univ) (P := P) (Q := Q)
    U Prod.fst Prod.snd (Eventually.of_forall fun _ _ => trivial)
    (Eventually.of_forall fun _ _ => trivial) (fun R _ => two_mean _ _ _)
  refine ⟨outside_draw U (fun t => t.1 i) ?_,outside_draw U (fun t => t.2 j) ?_,
    independent_pre ind (fun _ => i) (fun _ => j)⟩
  · intro z hit
    exact f z (Eventually.mono ((two_mean P Q _).mp hit)
      (fun _ h => (mean_const Q _).mp h))
  intro z hit
  exact g z ((mean_const P _).mp ((two_mean P Q _).mp hit))

/-- A redraw of the block away from h, followed by integration of
the h-block over the old model. -/
theorem reduce_positions [Finite I] (law : Splits D M)
    (oh : x h ∉ M) (hi : ApartAt D M (x h) (x i)) (hj : ApartAt D M (x h) (x j))
    (free : ¬ Algebraic D (insert (x j) M) (x i)) :
    ∃ (Y : Type) (E : StructureOn L Y) (y : I → Y) (N : Set Y), Enlargement D E ∧
      SameTuple D x E y ∧ ElementaryBase E N ∧ SeparateAt E N (y h) (y i) ∧
      ∀ k, x k ∈ insert (x j) M → y k ∈ N := by
  let _ : Nonempty X := ⟨x h⟩
  let A := {k | ¬ ApartAt D M (x h) (x k)}
  let B := Aᶜ
  let a : ↥A → X := fun k => x k.val
  let b : ↥B → X := fun k => x k.val
  let l : ↥A := ⟨h,outside_dependent oh⟩
  let r : ↥B := ⟨i,not_not.mpr hi⟩
  have ind : IndependentOver D M a b := by
    apply law.join
    intro u v
    have g : ApartAt D M (x h) (b v) := not_not.mp v.property
    exact law.sym ((law.split g (a u)).resolve_left u.property)
  obtain ⟨p,q,hp,hq,prod⟩ := ind
  obtain ⟨t,ht,diff⟩ := diffuse_type (M := insert (x j) M) (x := b) (i := r) free
  let U := TwoMean p t
  let f : I → ↥A ⊕ ↥B := fun k => if g : k ∈ A then .inl ⟨k,g⟩ else .inr ⟨k,g⟩
  let y (w : (↥A → X) × (↥B → X)) := Sum.elim w.1 w.2 ∘ f
  have eq : Sum.elim a b ∘ f = x := by
    funext k
    simp only [comp_apply,f]
    split <;> rfl
  have g (k : I) (hk : k ∉ A) :
      LiftBlock U y k = LiftBlock U Prod.snd (⟨k,hk⟩ : ↥B) := by
    apply (lift_equal U _ _).mpr
    exact Eventually.of_forall (fun _ => by simp [y,f,hk])
  refine ⟨_,_,LiftBlock U y,_,.step .self U,?_,power_base U (universal_base D),?_,?_⟩
  · intro P _ φ
    let R := fun (u : ↥A → X) (v : ↥B → X) => RealSat D φ (fun _ => ∅) (Sum.elim u v ∘ f)
    have hr : BinaryOver D M R := by
      have eta (w : ↥A ⊕ ↥B → X) : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w :=
        by funext z; cases z <;> rfl
      simp only [BinaryOver,R,eta]
      exact ⟨P,inferInstance,.subst id f φ,fun _ => ∅,by simp,fun _ => Iff.rfl⟩
    have sub : M ⊆ insert (x j) M := Set.subset_insert _ _
    have tr : RealizesType D M b t := fun _ h => ht _ (larger_base h sub)
    have test := realigned hp hq prod tr hr
    unfold R at test
    rw [eq] at test
    exact test.trans (power_truth U φ (fun _ => ∅) (fun _ _ => ∅)
      (fun _ _ => by simp [mean_const]) y).symm
  · have hl : LiftBlock U y h = LiftBlock U Prod.fst l := by
      apply (lift_equal U _ _).mpr
      have hm : h ∈ A := l.property
      exact Eventually.of_forall (fun _ => by simp [y,f,hm,l])
    rw [hl,g i r.property]
    exact independent_draws D p t l r (trace_diffuse hp oh) diff
  intro k hk
  have out : k ∉ A := by
    rcases hk with e|m
    · exact not_not.mpr (show ApartAt D M (x h) (x k) by rwa [e])
    have base : InBase M (Point (x k)) := fun _ => m
    have u : Traces D M (Point (x k)) (pure (Point (x k))) := by simp [Traces,base]
    have hh : Traces D M (Point (x h)) (p.map (fun u => u ∘ (fun _ : Unit => l))) :=
      marginal hp (fun _ : Unit => l)
    exact not_not.mpr (law.sym ⟨_,_,u,hh,fun R hr => by
      simpa only [Ultrafilter.coe_pure,eventually_pure] using
        (hh.2 (R (Point (x k))) (over_fix hr id base))⟩)
  let w : ↥B := ⟨k,out⟩
  rw [g _ out]
  refine ⟨x k,trivial,(lift_equal _ _ _).mpr ?_⟩
  exact (two_mean p t _).mpr ((mean_const p _).mpr
    (Eventually.mono (type_fixes ht (i := w) hk) fun _ eq => eq.symm))

end SparseFO
