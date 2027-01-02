module
public import SparseFO.SortFormation
import all SparseFO.Role

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} {A : Bare L Unit → Prop} {X I J : Type}
  {D : StructureOn L X} {R T : Signal L I}
variable [Fintype I] [DecidableEq I] {k l : ℕ} {u q : I → Bare L Unit} {r : Bare L I}
  {g : I → Bare L (Fin k ⊕ Unit)} {d : I → ℕ}

def BitRule {V : Type} (b : (Fin k → Prop) → Prop) (p : Fin k → Bare L V) : Bare L V :=
  AnyTest fun v : Subtype b => .allOf fun j => if v.val j then p j else .neg (p j)

theorem bit_rule {V : Type} (b : (Fin k → Prop) → Prop) (p : Fin k → Bare L V)
    (D : StructureOn L X) (v : V → X) :
    Interp D (BitRule b p) v ↔ b (fun j => Interp D (p j) v) := by
  rw [BitRule,any_test]
  have e (u : Subtype b) : Interp D (.allOf fun j => if u.val j then p j else .neg (p j)) v ↔
      (fun j => Interp D (p j) v) = u.val := by
    rw [funext_iff]
    apply forall_congr'
    intro j
    by_cases h : u.val j <;> simp [h,Interp,RealSat]
  simp only [e]
  exact ⟨fun ⟨z,t⟩ => t.symm ▸ z.property,fun h => ⟨⟨_,h⟩,rfl⟩⟩

def LineTest (r : Bare L I) (i : I) (j : Fin k) : Bare L (I ⊕ Fin k) :=
  .subst id (update Sum.inl i (Sum.inr j)) r

omit [Fintype I] in
theorem line_test (D : StructureOn L X) (r : Bare L I) (i : I) (a : Fin k → X)
    (x : I → X) (j : Fin k) :
    Interp D (LineTest r i j) (Sum.elim x a) ↔
      Line (X := fun _ : I => X) (Interp D r) i a x j := by
  have h : Sum.elim x a ∘ update Sum.inl i (Sum.inr j) = update x i (a j) := by
    funext z
    by_cases w : z = i <;> simp [w]
  simp only [Interp,LineTest,RealSat,comp_id,h]
  rfl

def ProfileDomain (u : Bare L Unit) (r : Bare L I) (i : I) (k l : ℕ) : Bare L (Fin k) :=
  .conj (.allOf fun j => .subst id (fun _ => j) u)
    (.conj (AllDifferent id) (.neg (.ex (.neg (BitRule (Regular l) (LineTest r i))))))

abbrev FlatMatrix (D : StructureOn L X) (r : Bare L I) : Matrix (fun _ : I => X) := Interp D r

def LegalList (u : Bare L Unit) (r : Bare L I) (i : I) (k l : ℕ) : Signal L (Fin k) :=
  fun _ D a => (∀ j, InsideTag D u (a j)) ∧ Injective a ∧ Valid l (FlatMatrix D r) i a

theorem profile_domain (u : Bare L Unit) (r : Bare L I) (i : I) (k l : ℕ)
    (X) (D : StructureOn L X) (v : Fin k → X) :
    Interp D (ProfileDomain u r i k l) v ↔ LegalList u r i k l X D v := by
  apply and_congr Iff.rfl
  apply and_congr (different_test id v Empty.elim)
  change (¬ ∃ x : I → X, ¬ Interp D (BitRule (Regular l) (LineTest r i)) (Sum.elim x v)) ↔ _
  simp only [not_exists,not_not,bit_rule]
  refine forall_congr' fun x => ?_
  exact iff_of_eq (congrArg (Regular l) (funext fun j => propext (line_test D r i v x j)))

def ProfileKernel (r : Bare L I) (i : I) (k : ℕ) : Bare L (Fin k ⊕ Fin k) :=
  let f := BitRule (k := k) Vote (LineTest r i)
  .neg (.ex (.neg (EquivalentTest (.subst id (Sum.map id Sum.inl) f)
    (.subst id (Sum.map id Sum.inr) f))))

theorem profile_kernel (r : Bare L I) (i : I) (k : ℕ) (X) (D : StructureOn L X)
    (v w : Fin k → X) :
    Interp D (ProfileKernel r i k) (Sum.elim v w) ↔
      Promote (FlatMatrix D r) i v = Promote (FlatMatrix D r) i w := by
  let f := BitRule (k := k) Vote (LineTest r i)
  have e (x : I → X) (a : Fin k → X) :
      Interp D f (Sum.elim x a) ↔ Promote (FlatMatrix D r) i a x :=
    (bit_rule _ _ _ _).trans (iff_of_eq (congrArg Vote
      (funext fun j => propext (line_test D r i a x j))))
  have changeArg (x : I → X) (h : Fin k → Fin k ⊕ Fin k) :
      Interp D (.subst id (Sum.map id h) f) (Sum.elim x (Sum.elim v w)) ↔
        Promote (FlatMatrix D r) i (Sum.elim v w ∘ h) x := by
    have t : Sum.elim x (Sum.elim v w) ∘ Sum.map id h = Sum.elim x (Sum.elim v w ∘ h) := by
      funext j; cases j <;> rfl
    simpa only [Interp,RealSat,comp_id,t] using e x (Sum.elim v w ∘ h)
  change (¬ ∃ x : I → X, ¬ Interp D (EquivalentTest (.subst id (Sum.map id Sum.inl) f)
    (.subst id (Sum.map id Sum.inr) f)) (Sum.elim x (Sum.elim v w))) ↔ _
  simp only [not_exists,not_not,equivalent_test,changeArg,funext_iff,eq_iff_iff]
  rfl

def ProfileData (D : StructureOn L X) (u q : I → Bare L Unit) (r : Bare L I)
    (g : I → Bare L (Fin k ⊕ Unit)) (l : ℕ) :=
  ∀ i, ListImage D (u i) (q i) (g i) (LegalList (u i) r i k l X D)
    (fun v w => Promote (FlatMatrix D r) i v = Promote (FlatMatrix D r) i w)

theorem form_profiles (h : SortFormation K A) (tags : ∀ i, A (u i))
    (r : Bare L I) (big : 4*l < k) :
    ∃ q g, (∀ i, A (q i)) ∧ ∀ X D, K X D →
      ProfileData (k := k) D u q r g l := by
  have one (i : I) := image_of_lists (t := 2*l+1) h (tags i) (by omega) (by omega)
    (LegalList (u i) r i k l)
    (Y := fun X => (I → X) → Prop) (fun _ D => Promote (FlatMatrix D r) i)
    ⟨_,profile_domain _ _ _ _ _⟩ ⟨_,profile_kernel _ _ _⟩ (fun _ _ _ a => a.1)
    (fun _ D _ hs v w hv hw eq => congrArg Subtype.val (positions_determine
      (R := FlatMatrix D r) (i := i) (L := l) ⟨v,hv.2⟩ ⟨w,hw.2⟩ _ hs.ge eq))
  choose q g t m using one
  exact ⟨q,g,t,fun X D a i => m i X D a⟩

end
end SparseFO

