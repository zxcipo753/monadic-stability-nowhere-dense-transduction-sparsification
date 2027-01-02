module
public import SparseFO.PresentationChecks

@[expose] public section
open Function
namespace SparseFO
variable {L : ℕ → Type} {I A X : Type} [DecidableEq I] [Finite A]
    {P : SortBook L I A} {D : StructureOn L X} {M : Set X} {C : QAtlas P D M}
    {k t s : ℕ} {i l r : I}

def PairRead (p : QExpr P (TwoRoles ⊕ Unit)) (x y z : QNode P D)
    (u : QFiber P D x.1 × QFiber P D y.1) (w : QFiber P D z.1) :=
  Feeds p D (AtTwo ⟨x.1,u.1⟩ ⟨y.1,u.2⟩) ⟨z.1,w⟩

theorem pair_read (h : BookLinked P D M C) (p : QExpr P (TwoRoles ⊕ Unit))
    (x y z : QNode P D) :
    ReadsTwo (PairChart (C x) (C y)) (C z) (PairRead p x y z) := by
  let v := Sum.elim (AtTwo x y) (Point z)
  let f : ∀ j, (C (v j)).slot → ((C x).slot ⊕ (C y).slot) ⊕ (C z).slot := by
    rintro ((_ | _) | _)
    · exact Sum.inl ∘ Sum.inl
    · exact Sum.inl ∘ Sum.inr
    exact Sum.inr
  apply over_congr (book_over h p v f)
  intro w
  apply iff_of_eq
  apply congrArg (p.run D)
  funext j
  rcases j with (_|_)|_ <;> rfl

variable [Finite I]

theorem allowed_pair_test (h : BookLinked P D M C) (p : QExpr P (TwoRoles ⊕ Unit))
    (pass : Interp D (PairTests p i l r s) Empty.elim)
    (left : ∀ x : QNode P D, x.1 = l → AllowedPoint D M (C x) x.2)
    (right : ∀ y : QNode P D, y.1 = r → AllowedPoint D M (C y) y.2)
    (z : QNode P D) (hz : z.1 = i) : AllowedPoint D M (C z) z.2 := by
  obtain ⟨onto,one,_,ban⟩ := (pair_tests _ _ _ _ _ _).mp pass
  obtain ⟨a,tag,yes⟩ := onto z hz
  let x := a (.inl ())
  let y := a (.inr ())
  have e : a = AtTwo x y := by funext j; rcases j with ⟨⟩|⟨⟩ <;> rfl
  rw [e] at yes
  have hit := (q_pair_domain p D x y).mpr ⟨_,yes⟩
  have pair : AllowedPoint D M (PairChart (C x) (C y)) (x.2,y.2) :=
    .pair (left x (tag (.inl ()))) (right y (tag (.inr ())))
      (book_binary h (QPairDomain p) x y) hit
      (fun bad => ban (restrict_rectangle (i := x.1) (j := y.1) bad))
  refine .image pair (pair_read h p x y z) ?_
  intro w
  constructor
  · intro g
    have eq : z = (⟨z.1,w⟩ : QNode P D) :=
      one (Sum.elim (AtTwo x y) (Point z)) (Sum.elim (AtTwo x y) (Point ⟨z.1,w⟩))
        yes g (fun _ => rfl)
    exact eq_of_heq (Sigma.mk.inj eq).2
  rintro rfl
  exact yes

def ListRead (p : QExpr P (Fin k ⊕ Unit)) (l : I) (z : QNode P D)
    (a : Fin k → QFiber P D l) (w : QFiber P D z.1) :=
  Feeds p D (fun j => ⟨l,a j⟩) ⟨z.1,w⟩

omit [Finite I] in
theorem list_read (h : BookLinked P D M C) (p : QExpr P (Fin k ⊕ Unit))
    (x z : QNode P D) :
    ReadsTwo (TupleChart fun _ : Fin k => C x) (C z) (ListRead p x.1 z) := by
  let v := Sum.elim (fun _ : Fin k => x) (Point z)
  let f : ∀ j, (C (v j)).slot → (Σ _ : Fin k, (C x).slot) ⊕ (C z).slot := by
    rintro (j|_)
    · exact fun a => Sum.inl ⟨j,a⟩
    exact Sum.inr
  apply over_congr (book_over h p v f)
  intro w
  apply iff_of_eq
  apply congrArg (p.run D)
  funext j
  cases j <;> rfl

omit [Finite I] in
theorem list_read_recovery (p : QExpr P (Fin k ⊕ Unit)) (l : I) (z : QNode P D)
    (recov : Recovered t (Feeds p D)) : Recovered t (ListRead p l z) := by
  intro u sz a b x y ha hb e
  have eq : (⟨z.1,x⟩ : QNode P D) = ⟨z.1,y⟩ :=
    recov u sz (fun j => ⟨l,a j⟩) (fun j => ⟨l,b j⟩) _ _ ha hb
      (fun j hj => congrArg (Sigma.mk l) (e j hj))
  exact eq_of_heq (Sigma.mk.inj eq).2

theorem allowed_list_test (h : BookLinked P D M C)
    (same : ∀ i (x y : QFiber P D i), C ⟨i,x⟩ = C ⟨i,y⟩)
    (p : QExpr P (Fin k ⊕ Unit)) (pos : 0 < t) (big : 2*t ≤ k+1)
    (pass : Interp D (ListTests p i l t) Empty.elim)
    (lower : ∀ x : QNode P D, x.1 = l → AllowedPoint D M (C x) x.2)
    (z : QNode P D) (hz : z.1 = i) : AllowedPoint D M (C z) z.2 := by
  obtain ⟨onto,recov⟩ := (list_tests _ _ _ _ _).mp pass
  obtain ⟨a,tag,yes⟩ := onto z hz
  have each (j) : ∃ b : QFiber P D l, a j = ⟨l,b⟩ := by
    have e := tag j
    rcases u : a j with ⟨i,b⟩
    rw [u] at e
    change i = l at e
    subst i
    exact ⟨_,rfl⟩
  choose b eq using each
  rw [show a = fun j => ⟨l,b j⟩ from funext eq] at yes
  let x : QNode P D := ⟨l,b ⟨0,by omega⟩⟩
  have ok (j) : AllowedPoint D M (C x) (b j) := by
    have g := lower ⟨l,b j⟩ rfl
    rw [same l _ x.2] at g
    exact g
  exact .list ok (list_read h p x z) yes (list_read_recovery p l z recov) pos big

end SparseFO
