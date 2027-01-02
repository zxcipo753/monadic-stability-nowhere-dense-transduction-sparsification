module
public import SparseFO.ScanRecipe

@[expose] public section
open Function Finset
namespace SparseFO

/-- The order of the variables in a decision tree can be chosen once
per finite binder. No traversal of a graph is involved. -/
abbrev BinderOrder (I : Type) [Fintype I] := I ≃ Fin (Fintype.card I)

def consecutive {I : Type} [Fintype I] (e : BinderOrder I) :=
  (List.finRange _).map e.symm

theorem consecutive_mem {I : Type} [Fintype I] (e : BinderOrder I) (i : I) :
    i ∈ consecutive e := List.mem_map.mpr ⟨e i,List.mem_finRange _,e.symm_apply_apply _⟩

theorem consecutive_once {I : Type} [Fintype I] (e : BinderOrder I) :
    (consecutive e).Nodup := (List.nodup_finRange _).map e.symm.injective

def truncateList {I : Type} [DecidableEq I] {A : I → Type} (f : ∀ i, Trunc (A i)) :
    (l : List I) → Trunc (∀ i, i ∈ l → A i)
  | [] => Trunc.mk (fun _ h => False.elim (List.not_mem_nil h))
  | i::l => (f i).bind fun x => (truncateList f l).map fun a j h =>
    if t : j = i then t.symm ▸ x else a j ((List.mem_cons.mp h).resolve_left t)

def finiteBundle {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
    (f : ∀ i, Trunc (A i)) : Trunc (∀ i, A i) :=
  (Fintype.truncEquivFin I).bind fun e =>
    (truncateList f (consecutive e)).map fun a i => a i (consecutive_mem e i)

deriving instance DecidableEq for Frozen

def sameFrozen {J : Type} [DecidableEq J] {k Q : ℕ} : DecidableEq (Frozen J k Q) := inferInstance

attribute [-instance] instDecidableEqFrozen

variable {P J : Type} {Q k l : ℕ}

abbrev Selection (J : Type) (k Q : ℕ) := Frozen J k Q × Fin k

def BinderFiles {Q : ℕ} : {l : ℕ} → {P : Type} → ScanRecipe Q l P → Type
  | _,_,.read _ => Unit
  | _,_,@ScanRecipe.combine _ _ _ I _ _ src _ => BinderOrder I × (∀ i, BinderFiles (src i))
  | _,_,.any r => BinderFiles r
  | _,_,.around _ r => BinderFiles r
  | l,_,@ScanRecipe.split _ _ _ J _ _ src sub =>
    BinderOrder J × BinderOrder (Selection J (dropSlots Q l) Q) ×
    (∀ i, BinderFiles (src i)) × (∀ z a, BinderFiles (sub z a))

/-- All orders are internal. The later readout is invariant under
every choice hidden by the truncation, including independent choices
in different subexpressions. -/
def binderFiles {Q : ℕ} : {l : ℕ} → {P : Type} → (r : ScanRecipe Q l P) → Trunc (BinderFiles r)
  | _,_,.read _ => Trunc.mk ()
  | _,_,@ScanRecipe.combine _ _ _ I _ _ src _ =>
    (Fintype.truncEquivFin I).bind fun e =>
      (finiteBundle fun i => binderFiles (src i)).map fun s => (e,s)
  | _,_,.any r => binderFiles r
  | _,_,.around _ r => binderFiles r
  | l,_,@ScanRecipe.split _ _ _ J _ _ src sub =>
    letI : DecidableEq (Frozen J (dropSlots Q l) Q) := sameFrozen
    (Fintype.truncEquivFin J).bind fun e =>
    (Fintype.truncEquivFin (Selection J (dropSlots Q l) Q)).bind fun f =>
    (finiteBundle fun i => binderFiles (src i)).bind fun s =>
    (finiteBundle fun z => finiteBundle fun a => binderFiles (sub z a)).map fun t => (e,f,s,t)

def pairBinder (m k : ℕ) : BinderOrder (Fin m × Option (Fin k)) :=
  ((Equiv.prodCongr (Equiv.refl _) (finSuccEquiv k).symm).trans finProdFinEquiv).trans
    (finCongr (by simp))

def oneBinder : BinderOrder Unit :=
  ⟨fun _ => ⟨0,by simp⟩,fun _ => (),fun _ => rfl,fun i => Fin.ext (by
    change (0 : ℕ) = i.val
    have e := i.isLt
    simp at e
    omega)⟩

end SparseFO
