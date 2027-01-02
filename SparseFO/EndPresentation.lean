module
public import SparseFO.EndCodes

@[expose] public section
open Function
open scoped Classical
namespace SparseFO
variable {X I : Type} {E O : X → X → Prop}

def EndAtom (t : Bool ⊕ Bool ⊕ Bool) (i j : I) : Bare EndLang I :=
  .atom (k := 2) (t,0,1) (Fin.cases i (fun _ => j))

def EndCoordEq (b : Bool) (i j : I) : Bare EndLang I := EndAtom (.inr (.inr b)) i j
def EndRelation (b : Bool) (i j : I) : Bare EndLang I := EndAtom (.inr (.inl b)) i j

def EndUp : CodeTests EndLang OrderedLang Unit where
  eq := EndCoordEq false (.inl ()) (.inr ())
  atom _ t := EndRelation t.1 (t.2.1,()) (t.2.2,())

def EndCodeGraph : Bare EndLang (Unit ⊕ Bool) :=
  let z := Sum.inl ()
  let x := Sum.inr false
  let y := Sum.inr true
  let p := EndRelation false x y
  .conj (EndCoordEq false z x)
    (PlusBit (.conj p (EndCoordEq true z y)) (.conj (.neg p) (EndCoordEq true z x)))

def EndPresentation : SortCodes OrderedLang EndLang Bool := ⟨EndDown,EndUp,EndCodeGraph⟩

theorem end_presents (s : Simple E) (O : X → X → Prop) :
    Presents EndPresentation (OrderedData E O) (EndData E O) (EndCode E) RootOf := by
  refine ⟨end_down s O,⟨fun x => ⟨Point (Anchor E x),rfl⟩,
    fun _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩,?_⟩
  intro z v
  have e : z = EndCode E (RootOf ∘ v) ↔
      RootOf z = RootOf (EndCode E (RootOf ∘ v)) ∧ TipOf z = TipOf (EndCode E (RootOf ∘ v)) :=
    ⟨fun h => ⟨congrArg RootOf h,congrArg TipOf h⟩,fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  rw [e,code_root,code_tip]
  apply and_congr Iff.rfl
  apply (plus_bit _ _ _ _ _).trans
  change (E (RootOf (v false)) (RootOf (v true)) ∧ TipOf z = RootOf (v true) ∨
    ¬ E (RootOf (v false)) (RootOf (v true)) ∧ TipOf z = RootOf (v false)) ↔ _
  simp only [comp_apply]
  split <;> simp_all

def AnchorEdge : Bare EndLang TwoRoles :=
  let x := Sum.inl ()
  let y := Sum.inr ()
  .conj (EndCoordEq true x x) (.conj (EndCoordEq true y y) (EndRelation false x y))

def EdgeName : Bare EndLang (TwoRoles ⊕ Unit) :=
  .conj (EndCoordEq false (.inr ()) (.inl (.inl ())))
    (EndCoordEq true (.inr ()) (.inl (.inr ())))

def EndRules (d : ℕ) (b : Bool) : SortRule EndLang :=
  if b then .pair .real .real d AnchorEdge EdgeName else .real

theorem end_rules {d : ℕ} (O : X → X → Prop) (ban : ¬ RectangleOf E d)
    (x : DirectedEnd E) : ∃ b, ByRule (EndData E O) (EndCode E) (EndRules d b) x := by
  have basic (x : X) : ByRule (EndData E O) (EndCode E) .real (Anchor E x) :=
    ⟨x,code_anchor x⟩
  by_cases h : IsOld x
  · rw [← anchor_root x h]
    exact ⟨false,basic _⟩
  refine ⟨true,?_,_,_,basic (RootOf x),basic (TipOf x),⟨rfl,rfl,x.property.resolve_left h⟩,?_⟩
  · rintro ⟨a,b,ia,ib,t⟩
    apply ban
    by_cases ne : Nonempty (Fin d)
    · have ha (i) : Anchor E (RootOf (a i)) = a i :=
        anchor_root _ (Eq.symm (t i ne.some).1)
      have hb (i) : Anchor E (RootOf (b i)) = b i :=
        anchor_root _ (Eq.symm (t ne.some i).2.1)
      exact ⟨RootOf ∘ a,RootOf ∘ b,
        fun i j e => ia ((ha i).symm.trans ((congrArg (Anchor E) e).trans (ha j))),
        fun i j e => ib ((hb i).symm.trans ((congrArg (Anchor E) e).trans (hb j))),
        fun i j => (t i j).2.2⟩
    exact ⟨RootOf ∘ a,RootOf ∘ b,fun i => (ne ⟨i⟩).elim,
      fun i => (ne ⟨i⟩).elim,fun i => (ne ⟨i⟩).elim⟩
  intro y
  change (RootOf y = RootOf x ∧ TipOf y = TipOf x) ↔ x = y
  exact ⟨fun e => Subtype.ext (Prod.ext e.1.symm e.2.symm),by rintro rfl; exact ⟨rfl,rfl⟩⟩

abbrev GraphOrderClass := ∀ X : Type, (X → X → Prop) → (X → X → Prop) → Prop
def OrderedClass (K : GraphOrderClass) : Structures OrderedLang := fun X D =>
  ∃ E O, K X E O ∧ D = OrderedData E O

def LeafClass (K : GraphOrderClass) : GraphOrderClass :=
  fun Y G R => ∃ X E O, K X E O ∧
    (⟨Y,G,R⟩ : Σ Z : Type, (Z → Z → Prop) × (Z → Z → Prop)) =
    ⟨DirectedEnd E,EndMatch,EndOrder E O⟩

theorem leaves_dependent {K : GraphOrderClass} (dep : MonadicallyDependent (OrderedClass K))
    (simpG : ∀ X E O, K X E O → Simple E) (d : ℕ)
    (ban : ∀ X E O, K X E O → ¬ RectangleOf E d) :
    MonadicallyDependent (OrderedClass (LeafClass K)) := by
  apply matrices_dependent
  intro P _ f
  let σ : ∀ n, OrderedLang n → EndLang n := fun _ t => (.inl t.1,t.2)
  obtain ⟨n,h⟩ := generated_omission (dependent_matrices dep) EndPresentation
    (EndRules d) P (RenameRel σ f)
  refine ⟨n,?_⟩
  rintro Y _ ⟨⟨G,R,⟨X,E,O,k,eq⟩,rfl⟩,fin⟩ m ⟨a,b,t⟩
  cases eq
  have inc : Injective (Anchor E) := fun _ _ e => congrArg RootOf e
  have front : GeneratedSorts (FiniteInputs (OrderedClass K)) EndPresentation
      (EndRules d) _ (EndData E O) :=
    ⟨X,OrderedData E O,EndCode E,RootOf,⟨⟨_,_,k,rfl⟩,Finite.of_injective _ inc⟩,
      end_presents (simpG _ _ _ k) _,end_rules _ (ban _ _ _ k)⟩
  have back : ∀ n r v, EndData E O n (σ n r) v ↔
      OrderedData EndMatch (EndOrder E O) n r v := by
    rintro _ ⟨(_|_),_,_⟩ _ <;> exact Iff.rfl
  exact h _ _ front m ⟨a,b,fun i j => (rename_rel back f m _).trans (t i j)⟩

end SparseFO
