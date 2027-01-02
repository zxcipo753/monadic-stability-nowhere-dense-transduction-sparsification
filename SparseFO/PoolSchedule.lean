module
public import SparseFO.PoolLayer
public import SparseFO.Serialize
public import SparseFO.Enumeration

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

theorem formula_menu (L : ℕ → Type) [∀ n, Countable (L n)] (I : Type) [Fintype I] :
    ∃ b : ℕ → Bare L I, ∀ p : Bare L I, ∃ i, ∀ (X : Type) [Nonempty X]
      (D : StructureOn L X), Interp D p = Interp D (b i) := by
  obtain ⟨f,h⟩ := Countable.exists_injective_nat (Σ n, L n)
  let c : SymbolIndex L := ⟨f,h⟩
  let e := Fintype.equivFin I
  let g := fun i => (e i).val
  let z (p : Bare L I) := Encodable.encode (Serialize c p Empty.elim g)
  let b := fun i => if t : ∃ p, z p = i then t.choose else (.allOf (I := Empty) Empty.elim : Bare L I)
  refine ⟨b,fun p => ⟨z p,?_⟩⟩
  have hit : ∃ q, z q = z p := ⟨_,rfl⟩
  have eq : Serialize c (b (z p)) Empty.elim g = Serialize c p Empty.elim g := by
    apply Encodable.encode_injective
    change z (b (z p)) = z p
    unfold b
    rw [dite_eq_left hit]
    exact hit.choose_spec
  intro Y _ A
  let a := Classical.ofNonempty (α := Y)
  funext v
  let H := NumberedModel c A a
  let w := List.ofFn (v ∘ e.symm) ++ []
  have truth (q : Bare L I) : CodeSat H (Serialize c q Empty.elim g) w ↔ Interp A q v := by
    have t := serialize_truth c H q Empty.elim g w Empty.elim (fun i => i.elim)
    have l : Lookup H.point w ∘ g = v := funext fun i =>
      (lookup_front H.point (v ∘ e.symm) [] (e i)).trans (congrArg v (e.symm_apply_apply i))
    rw [l,show DecodedModel c H = A from numbered_model _ _ _] at t
    exact t
  exact propext ((truth p).symm.trans (by rw [← eq]; exact truth _))

def MenuAt (L : ℕ → Type) [∀ n, Countable (L n)] (I : Type) [Fintype I] :=
  (formula_menu L I).choose

abbrev PoolJob := (ℕ × ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ)

theorem repeat_jobs : ∃ j : ℕ → PoolJob, ∀ a m, ∃ n ≥ m, j n = a := by
  obtain ⟨f,h⟩ := Countable.exists_injective_nat PoolJob
  let g := invFun f
  exact ⟨fun n => g (Nat.unpair n).1,fun a m =>
    ⟨Nat.pair (f a) m,Nat.right_le_pair _ _,by simp [g,leftInverse_invFun h a]⟩⟩

def OnlyBelow (n : ℕ) (p : RealFO (PoolLang L) I J) :=
  ∀ (W : Type) (E F : StructureOn (PoolLang L) W),
    (∀ k r, (∀ i, KeyOf r = some i → i < n) → ∀ v, E k r v ↔ F k r v) →
    ∀ a w, RealSat E p a w ↔ RealSat F p a w

theorem only_below (p : RealFO (PoolLang L) I J) : ∀ᶠ n in atTop, OnlyBelow n p := by
  induction p with
  | eq | mark => exact Eventually.of_forall fun _ _ _ _ _ _ _ => Iff.rfl
  | atom r f =>
    filter_upwards [eventually_gt_atTop ((KeyOf r).getD 0)] with n h
    exact fun _ _ _ t _ _ => t _ _ (fun i e => by simpa [e] using h) _
  | neg _ ih =>
    filter_upwards [ih] with n h
    exact fun _ _ _ g a w => not_congr (h _ _ _ g a w)
  | conj _ _ ih jh =>
    filter_upwards [ih,jh] with n h k
    exact fun _ _ _ g a w => and_congr (h _ _ _ g a w) (k _ _ _ g a w)
  | allOf _ ih =>
    filter_upwards [eventually_all.mpr ih] with n h
    exact fun _ _ _ g a w => forall_congr' fun j => h j _ _ _ g a w
  | ex _ ih =>
    filter_upwards [ih] with n h
    exact fun _ _ _ g a w => exists_congr fun _ => h _ _ _ g a _
  | subst _ _ _ ih =>
    filter_upwards [ih] with n h
    exact fun _ _ _ g _ _ => h _ _ _ g _ _

end
end SparseFO
