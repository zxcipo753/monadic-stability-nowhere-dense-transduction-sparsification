module
public import SparseFO.Trapping

@[expose] public section
open Filter Function
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X T S I J : Type} {D : StructureOn L X} {N M : Set X}
  {P : Ultrafilter (Bool → X)} {v : Bool → X} {c : Bool} {n : ℕ}

theorem lower_filter [Nonempty X] {U : Ultrafilter T}
    {p : Ultrafilter (I → PowerSpace U X)} (h : Mean p (InBase (DiagonalAt U '' N))) :
    ∃ q : Ultrafilter (I → X), Mean q (InBase N) ∧
      ∀ F, Mean p F ↔ Mean q (fun a => F (DiagonalAt U ∘ a)) := by
  let f := invFun (DiagonalAt (W := X) U)
  have left : LeftInverse f (DiagonalAt U) := leftInverse_invFun (diag_inj U)
  refine ⟨p.map (fun a => f ∘ a),?_,?_⟩
  · simp only [Mean,Ultrafilter.coe_map,eventually_map]
    apply Eventually.mono h
    intro a ha i
    obtain ⟨x,hx,t⟩ := ha i
    change f (a i) ∈ N
    rwa [← t,left x]
  intro F
  simp only [Mean,Ultrafilter.coe_map,eventually_map]
  apply eventually_congr
  apply Eventually.mono h
  intro a ha
  have e : DiagonalAt U ∘ f ∘ a = a := by
    funext i
    obtain ⟨x,_,t⟩ := ha i
    simp only [comp_apply,← t,left x]
  rw [e]

theorem lift_marginal [Nonempty X] {U : Ultrafilter T} {W : Ultrafilter S}
    {a : T → I → X} {b : T → J → X}
    (h : IndependentOver (PowerModel D U) (DiagonalAt U '' N) (LiftBlock U a) (LiftBlock U b))
    (f : S → T) (e : ∀ R, Mean W (R ∘ f) ↔ Mean U R) :
    IndependentOver (PowerModel D W) (DiagonalAt W '' N)
      (LiftBlock W (a ∘ f)) (LiftBlock W (b ∘ f)) := by
  obtain ⟨p,q,hp,hq,t⟩ := h
  obtain ⟨p',bp,ep⟩ := lower_filter hp.1
  obtain ⟨q',bq,eq⟩ := lower_filter hq.1
  apply power_joint W _ _ bp bq
  intro R hr
  obtain ⟨F,hF,s⟩ := power_compare U hr
  refine (e (fun z => R (a z) (b z))).trans ((s _ _).symm.trans ((t F hF).trans ?_))
  change Mean p (fun a => Mean q (F a)) ↔ _
  rw [ep]
  apply mean_congr
  intro x
  rw [eq]
  exact mean_congr _ (fun y => (s (fun _ => x) (fun _ => y)).trans (mean_const _ _))

abbrev PairRow (n : ℕ) := Fin n × Bool
def RowPair (w : PairRow n → X) (i : Fin n) (c : Bool) := w (i,c)
def MoreRow (u : Bool → X) (w : PairRow n → X) (i : PairRow (n+1)) : X :=
  Fin.cons (α := fun _ => X) (u i.2) (fun j => w (j,i.2)) i.1
def OldRows (w : PairRow (n+1) → X) (i : PairRow n) := w (i.1.succ,i.2)

def PrefixDraw (P : Ultrafilter (Bool → X)) (n : ℕ) : Ultrafilter (PairRow n → X) :=
  match n with
  | 0 => pure (fun i => i.1.elim0)
  | m+1 => (TwoMean (PrefixDraw P m) P).map (fun t => MoreRow t.2 t.1)

theorem prefix_step (P : Ultrafilter (Bool → X)) (F : (PairRow (n+1) → X) → Prop) :
    Mean (PrefixDraw P (n+1)) F ↔ Mean (PrefixDraw P n) (fun w => Mean P (fun u => F (MoreRow u w))) :=
  two_mean _ _ (fun t => F (MoreRow t.2 t.1))

theorem prefix_marginal (P : Ultrafilter (Bool → X)) (i : Fin n) (R : (Bool → X) → Prop) :
    Mean (PrefixDraw P n) (R ∘ (fun w => RowPair w i)) ↔ Mean P R := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [prefix_step]
    cases i using Fin.cases with
    | zero => exact mean_const (PrefixDraw P n) (Mean P R)
    | succ j => exact (mean_congr _ (fun _ => mean_const _ _)).trans (ih j)

theorem prefix_inside (h : Mean P (InBase M)) (n : ℕ) :
    Mean (PrefixDraw P n) (InBase M) := by
  apply eventually_all.mpr
  rintro ⟨i,c⟩
  exact (prefix_marginal P i (fun u => u c ∈ M)).mpr (h.mono (fun _ t => t c))

def MixAt (c : Bool) (x y : X) := fun i : Bool => if i = c then x else y

variable [Nonempty X]

theorem prefix_independent (law : Splits (PowerModel D (PrefixDraw P n))
      (DiagonalAt (PrefixDraw P n) '' N))
    (pair : ApartAt D N (v c) (v (!c)))
    (free : ∀ e, ApartAt (PowerModel D P) (DiagonalAt P '' N)
      (DiagonalAt P (v c)) (LiftBlock P id e)) :
    let W := PrefixDraw P n
    IndependentOver (PowerModel D W) (DiagonalAt W '' N) (Point (DiagonalAt W (v c)))
      (WithOne (LiftBlock W id) (DiagonalAt W (v (!c)))) := by
  let W := PrefixDraw P n
  apply law.join
  rintro _ (_|⟨i,e⟩)
  · exact diagonal_pair pair W
  have h : IndependentOver (PowerModel D P) (DiagonalAt P '' N)
      (LiftBlock P (fun _ => Point (v c))) (LiftBlock P (fun u => Point (u e))) := free e
  exact lift_marginal h (fun w => RowPair w i) (prefix_marginal P i)

theorem vary_last {R : (PairRow (n+1) → X) → Prop} (hr : Over D ∅ R)
    (law : Splits (PowerModel D (PrefixDraw P n)) (DiagonalAt (PrefixDraw P n) '' N))
    (out : v c ∉ N) (pair : ApartAt D N (v c) (v (!c)))
    (free : ∀ e, ApartAt (PowerModel D P) (DiagonalAt P '' N)
      (DiagonalAt P (v c)) (LiftBlock P id e))
    (hit : Mean (PrefixDraw P n) (fun w => R (MoreRow v w))) :
    ∃ q : Ultrafilter (Unit → PowerSpace (PrefixDraw P n) X),
      (∀ z, ¬ Mean q (fun a => a () = z)) ∧
      Mean q (fun a => ∃ y, a () = DiagonalAt (PrefixDraw P n) y ∧
        Mean (PrefixDraw P n) (fun w => R (MoreRow (MixAt c y (v (!c))) w))) := by
  let W := PrefixDraw P n
  let f : PairRow (n+1) → Unit ⊕ (Unit ⊕ PairRow n) := fun t =>
    Fin.cases (if t.2 = c then .inl () else .inr (.inl ()))
      (fun j => .inr (.inr (j,t.2))) t.1
  let G := fun (a : Unit → X) (w : Unit ⊕ PairRow n → X) => R (Sum.elim a w ∘ f)
  have hg : BinaryOver D N G := by
    have eta (u : Unit ⊕ (Unit ⊕ PairRow n) → X) :
        Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by funext i; cases i <;> rfl
    simpa only [BinaryOver,G,eta] using over_pre (larger_base hr (Set.empty_subset N)) f
  obtain ⟨S,hS,t⟩ := power_compare W hg
  let b := WithOne (LiftBlock W id) (DiagonalAt W (v (!c)))
  have eq (y) : S (Point (DiagonalAt W y)) b ↔
      Mean W (fun w => R (MoreRow (MixAt c y (v (!c))) w)) := by
    have E : b = LiftBlock W (fun w => WithOne w (v (!c))) := by
      funext i; cases i <;> rfl
    rw [E]
    refine (t (fun _ => Point y) _).trans (mean_congr W fun w => ?_)
    have g : Sum.elim (Point y) (WithOne w (v (!c))) ∘ f = MoreRow (MixAt c y (v (!c))) w := by
      funext z
      rcases z with ⟨j,k⟩
      cases j using Fin.cases with
      | zero => by_cases e : k = c <;> simp [f,MoreRow,MixAt,WithOne,Point,e]
      | succ j => rfl
    unfold G
    rw [g]
  have ok : S (Point (DiagonalAt W (v c))) b := by
    rw [eq,show MixAt c (v c) (v (!c)) = v by funext i; cases c <;> cases i <;> rfl]
    exact hit
  obtain ⟨q,u,hq,hu,g⟩ := prefix_independent law pair free
  refine ⟨q,point_diffuse (diag_out _ out) hq,?_⟩
  apply Eventually.mono (hq.1.and ((product_inner hq hu hS).mp ((g S hS).mp ok)))
  rintro a ⟨ha,yes⟩
  obtain ⟨y,_,e⟩ := ha ()
  exact ⟨y,e.symm,(eq y).mp (by rwa [show Point (DiagonalAt W y) = a from funext fun _ => e])⟩

end SparseFO
