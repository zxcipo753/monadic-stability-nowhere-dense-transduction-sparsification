module
public import SparseFO.OrderedLeaves

@[expose] public section
open Function
open scoped Classical
namespace SparseFO
variable {X I : Type} {E O : X → X → Prop}

abbrev OrderedLang (n : ℕ) := Bool × Fin n × Fin n
def OrderedData (E O : X → X → Prop) : StructureOn OrderedLang X :=
  fun _ t v => (if t.1 then O else E) (v t.2.1) (v t.2.2)

abbrev EndLang (n : ℕ) := (Bool ⊕ Bool ⊕ Bool) × Fin n × Fin n
def EndData (E O : X → X → Prop) : StructureOn EndLang (DirectedEnd E) :=
  fun _ t v =>
    let x := v t.2.1
    let y := v t.2.2
    Sum.elim (fun b => (if b then EndOrder E O else EndMatch) x y)
      (Sum.elim (fun b => (if b then O else E) (RootOf x) (RootOf y))
        (fun b => (if b then TipOf x else RootOf x) = RootOf y)) t.1

noncomputable def EndCode (E : X → X → Prop) (a : Bool → X) : DirectedEnd E :=
  if h : E (a false) (a true) then ⟨(a false,a true),.inr h⟩ else Anchor E (a false)

theorem code_root (a : Bool → X) : RootOf (EndCode E a) = a false := by
  unfold EndCode
  split <;> rfl

theorem code_tip (a : Bool → X) : TipOf (EndCode E a) =
    if E (a false) (a true) then a true else a false := by
  by_cases h : E (a false) (a true) <;> simp [EndCode,h,TipOf,Anchor]

theorem code_old (s : Simple E) (a : Bool → X) :
    IsOld (EndCode E a) ↔ ¬ E (a false) (a true) := by
  unfold IsOld
  rw [code_root,code_tip]
  split
  · rename_i h
    exact iff_of_false (fun e => s.1 _ (e ▸ h)) (not_not.mpr h)
  simp_all

theorem code_anchor (x : X) : EndCode E (fun _ => x) = Anchor E x := by
  apply Subtype.ext
  exact Prod.ext (code_root _) ((code_tip _).trans (ite_self _))

theorem end_onto (E : X → X → Prop) : Surjective (EndCode E) := by
  intro x
  refine ⟨EndPair (RootOf x) (TipOf x),Subtype.ext (Prod.ext (code_root _) ?_)⟩
  change TipOf (EndCode E (EndPair (RootOf x) (TipOf x))) = TipOf x
  rw [code_tip]
  change (if E (RootOf x) (TipOf x) then TipOf x else RootOf x) = TipOf x
  split
  · rfl
  exact x.property.resolve_right (by assumption)

def OrdAtom {P : Type} (b : Bool) (i j : I) : RealFO OrderedLang P I :=
  .atom (k := 2) (b,0,1) (Fin.cases i (fun _ => j))

def IsEndCode (a : Bool → I) : Bare OrderedLang I := OrdAtom false (a false) (a true)

def SlotEq (a b : Bool → I) (i j : Bool) : Bare OrderedLang I :=
  let f := fun x y => RealFO.eq (a x) (b y)
  let t := fun x => if j then PlusBit (.conj (IsEndCode b) (f x true))
    (.conj (.neg (IsEndCode b)) (f x false)) else f x false
  if i then PlusBit (.conj (IsEndCode a) (t true))
    (.conj (.neg (IsEndCode a)) (t false)) else t false

def Coord (x : DirectedEnd E) (i : Bool) := if i then TipOf x else RootOf x

theorem slot_eq (a b : Bool → I) (i j : Bool) (v : I → X) :
    Interp (OrderedData E O) (SlotEq a b i j) v ↔
    Coord (EndCode E (v ∘ a)) i = Coord (EndCode E (v ∘ b)) j := by
  have ev (u : Bool → I) :
      Interp (OrderedData E O) (IsEndCode u) v ↔ E (v (u false)) (v (u true)) := Iff.rfl
  have h (u : Bool → I) :
      RealSat (OrderedData E O) (IsEndCode u) Empty.elim v ↔ E (v (u false)) (v (u true)) := ev u
  cases i <;> cases j <;>
    simp only [SlotEq,Interp,plus_bit,RealSat,h,Coord,code_tip,code_root,comp_apply,
      Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> simp_all

def EndTest (b : Bool ⊕ Bool ⊕ Bool) (x y : Bool → I) : Bare OrderedLang I :=
  match b with
  | .inl false => .conj (IsEndCode x) (.conj (SlotEq x y false true) (SlotEq x y true false))
  | .inl true => .conj (.neg (IsEndCode x)) (PlusBit (OrdAtom true (x false) (y false))
      (.conj (.eq (x false) (y false)) (IsEndCode y)))
  | .inr (.inl b) => OrdAtom b (x false) (y false)
  | .inr (.inr b) => SlotEq x y b false

def EndDown : CodeTests OrderedLang EndLang Bool where
  eq := .conj (SlotEq Sum.inl Sum.inr false false) (SlotEq Sum.inl Sum.inr true true)
  atom _ t := EndTest t.1 (Prod.mk t.2.1) (Prod.mk t.2.2)

theorem end_down (s : Simple E) (O : X → X → Prop) :
    RealizesCodes EndDown (OrderedData E O) (EndData E O) (EndCode E) := by
  refine ⟨end_onto _,?_,?_⟩
  · intro a b
    apply Iff.trans (and_congr (slot_eq _ _ _ _ _) (slot_eq _ _ _ _ _))
    exact ⟨fun h => Subtype.ext (Prod.ext h.1 h.2),fun h =>
      ⟨congrArg RootOf h,congrArg TipOf h⟩⟩
  rintro n ⟨t,i,j⟩ v
  let x := Prod.mk i (β := Bool)
  let y := Prod.mk j (β := Bool)
  have k (p : Bool → Fin n × Bool) :
      Interp (OrderedData E O) (IsEndCode p) v ↔ ¬ IsOld (EndCode E (v ∘ p)) :=
    (not_not.symm.trans (not_congr (code_old s (v ∘ p))).symm)
  rcases t with (_|_)|t
  · exact and_congr (k x) (and_congr (slot_eq x y false true v) (slot_eq x y true false v))
  · change Interp (OrderedData E O) (EndTest (.inl true) x y) v ↔
      EndOrder E O (EndCode E (v ∘ x)) (EndCode E (v ∘ y))
    unfold EndOrder
    rw [code_root,code_root,code_old s]
    exact and_congr Iff.rfl ((plus_bit _ _ _ _ _).trans (or_congr Iff.rfl
      (and_congr Iff.rfl (k y))))
  rcases t with b|b
  · change Interp (OrderedData E O) (OrdAtom b (x false) (y false)) v ↔
      (if b then O else E) (RootOf (EndCode E (v ∘ x))) (RootOf (EndCode E (v ∘ y)))
    rw [code_root,code_root]
    exact Iff.rfl
  exact slot_eq x y b false v

end SparseFO
