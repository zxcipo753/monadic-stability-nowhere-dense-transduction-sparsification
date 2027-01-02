module
public import SparseFO.PressAround
public import SparseFO.PressDispatch

@[expose] public section
open Function Finset
namespace SparseFO


variable {n Q l : ℕ} {I P : Type}

def weave (g : BitStore) (b : ℕ) (x : Fin n) :
    {l : ℕ} → {P I : Type} → (r : ScanRecipe Q l P) → BinderFiles r → TrailStack n l →
      BitStore → PinJobs n P I → Press n (Assembly n I)
  | _,_,_,.read j,_,_,d,f => pressSlots x d (fun y => pressWire (f j y))
  | _,_,_,@ScanRecipe.combine _ _ _ _ _ _ src tab,c,F,d,f =>
    pressCombine c.1 x d (fun j => weave g b x (src j) (c.2 j) F d f) tab
  | _,_,_,.any src,c,F,d,f =>
    pressLookup d x (weave g b x src c F d f) (fun _ _ => deposit true)
  | _,_,_,.around z src,c,F,d,f =>
    pressAround g d x b z (weave g b x src c F d f)
  | _,_,_,@ScanRecipe.split _ _ _ _ _ _ src sub,c,F,d,f =>
    (scanLive n d).thenDo fun live =>
      if live then
        pressDispatch g d F x Q b c.1 c.2.1
          (fun j => weave g b x (src j) (c.2.2.1 j) F d f)
          (fun G w z r a => weave g b x (sub z r) (c.2.2.2 z r) G w a)
      else pressCombine emptyBinder x d Empty.elim (fun _ => false)

noncomputable def scanCharge (g : BitStore) (b : ℕ) (x : Fin n) (r : ScanRecipe Q l P)
    (F : TrailStack n l) (d : BitStore) :=
  8*(dispatchVisits n g x r F d + physicalSites n g b x r F d)

variable {J : Type} [Fintype J] [DecidableEq J]

theorem charge_combine (g : BitStore) (b : ℕ) (x : Fin n) (src : J → ScanRecipe Q l P)
    (tab : (J → Bool) → Bool) (F : TrailStack n l) (d : BitStore) :
    scanCharge g b x (.combine src tab) F d = ∑ j, scanCharge g b x (src j) F d := by
  simp only [scanCharge,dispatchVisits,physicalSites,← sum_add_distrib,mul_sum]

open scoped Classical in
theorem charge_split (g : BitStore) (b : ℕ) (x : Fin n) (src : J → ScanRecipe Q l P)
    (sub : ForkCalls J (dropSlots Q l) Q (ScanRecipe Q (l+1) (Frozen J (dropSlots Q l) Q)))
    (F : TrailStack n l) (d : BitStore) (h : readLive n d = true) :
    let r := Radius Q
    let a := (siteCode (3*r)).eval n g d
    let B := traceBlocks n g d r
    scanCharge g b x (.split src sub) F d =
      8*(forkVisits n g d l r + clusterBank g a r b B) +
        ((∑ j, scanCharge g b x (src j) F d) +
        descendants g d F x Q (J := J) (fun G w z v => scanCharge g b x (sub z v) G w)) := by
  simp only [scanCharge,dispatchVisits,physicalSites,ite_eq_left h,descendants,clusterBank,clusterReads,
    mul_add,mul_sum,sum_add_distrib]
  omega

theorem summand_le {X : Type} [Fintype X] (f : X → ℕ) (i : X) : f i ≤ ∑ j, f j :=
  single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)

end SparseFO
