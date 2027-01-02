module
public import SparseFO.Ground

@[expose] public section
open Filter
namespace SparseFO

variable {I : Type} {X : I → Type}

def AlmostEq (U : Ultrafilter I) (X : I → Type) : Setoid (∀ i, X i) where
  r x y := ∀ᶠ i in (U : Filter I), x i = y i
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun h => h.mono fun _ e => e.symm,
    fun a b => (a.and b).mono fun _ e => e.1.trans e.2⟩

abbrev Ultra (U : Ultrafilter I) (X : I → Type) := Quotient (AlmostEq U X)

def LiftPoint (U : Ultrafilter I) (x : ∀ i, X i) : Ultra U X := Quotient.mk _ x

theorem lift_equal (U : Ultrafilter I) (x y : ∀ i, X i) :
    LiftPoint U x = LiftPoint U y ↔ Mean U (fun i => x i = y i) :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

def Fiber (v : List (∀ i, X i)) (i : I) := v.map (fun a => a i)

noncomputable def ReadBack {U : Ultrafilter I} (v : List (Ultra U X)) :=
  Fiber (v.map Quotient.out)

theorem read_back (U : Ultrafilter I) (v : List (∀ i, X i)) :
    ∀ᶠ i in (U : Filter I), ReadBack (v.map (LiftPoint U)) i = Fiber v i := by
  induction v with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons a v ih =>
    have h := (lift_equal U (LiftPoint U a).out a).mp (Quotient.out_eq _)
    exact (Filter.Eventually.and h ih).mono fun i e =>
      congrArg₂ List.cons e.1 e.2

noncomputable def UltraModel (U : Ultrafilter I) (D : ∀ i, CountModel (X i)) :
    CountModel (Ultra U X) where
  point := LiftPoint U fun i => (D i).point
  func f v := LiftPoint U fun i => (D i).func f (ReadBack v i)
  pred r v := Mean U fun i => (D i).pred r (ReadBack v i)

theorem ultra_fun (U : Ultrafilter I) (D : ∀ i, CountModel (X i)) (f : ℕ)
    (v : List (∀ i, X i)) :
    (UltraModel U D).func f (v.map (LiftPoint U)) =
      LiftPoint U (fun i => (D i).func f (Fiber v i)) :=
  (lift_equal U _ _).mpr ((read_back U v).mono fun i e => congrArg ((D i).func f) e)

theorem ultra_pred (U : Ultrafilter I) (D : ∀ i, CountModel (X i)) (r : ℕ)
    (v : List (∀ i, X i)) :
    (UltraModel U D).pred r (v.map (LiftPoint U)) ↔
      Mean U (fun i => (D i).pred r (Fiber v i)) :=
  eventually_congr ((read_back U v).mono fun i e => iff_of_eq (congrArg ((D i).pred r) e))

theorem ultra_truth (U : Ultrafilter I) (D : ∀ i, CountModel (X i))
    (p : FormulaCode) (v : List (∀ i, X i)) :
    CodeSat (UltraModel U D) p (v.map (LiftPoint U)) ↔
    Mean U (fun i => CodeSat (D i) p (Fiber v i)) := by
  let d := fun i => (D i).point
  have pt : (UltraModel U D).point = LiftPoint U d := rfl
  induction p generalizing v with
  | eq a b =>
    rw [CodeSat,pt,← map_lookup,← map_lookup,lift_equal]
    exact mean_congr _ fun i => by
      change Lookup d v a i = Lookup d v b i ↔
        Lookup (d i) (v.map (fun x => x i)) a = Lookup (d i) (v.map (fun x => x i)) b
      rw [← map_lookup (fun x : ∀ i, X i => x i) d v a,
        ← map_lookup (fun x : ∀ i, X i => x i) d v b]
  | rel r l =>
    rw [CodeSat,pt,← map_args,ultra_pred]
    exact mean_congr _ fun i => by
      rw [CodeSat]
      exact iff_of_eq (congrArg ((D i).pred r) (map_args (fun x : ∀ i, X i => x i) d v l))
  | bind f l p ih =>
    rw [CodeSat,pt,← map_args,ultra_fun]
    apply (ih ((fun i => (D i).func f (Fiber (ArgsAt d v l) i)) :: v)).trans
    refine mean_congr _ fun i => ?_
    rw [CodeSat]
    change CodeSat (D i) p ((D i).func f (Fiber (ArgsAt d v l) i) :: Fiber v i) ↔ _
    rw [show Fiber (ArgsAt d v l) i = ArgsAt (D i).point (Fiber v i) l from
      map_args (fun x : ∀ i, X i => x i) d v l]
  | neg p ih =>
    simp only [CodeSat,ih,mean_neg]
  | both p q ih jh =>
    simp only [CodeSat,ih,jh,Mean,eventually_and]
  | ex p ih =>
    rw [CodeSat]
    constructor
    · rintro ⟨x,h⟩
      have eq : LiftPoint U x.out = x := Quotient.out_eq x
      rw [← eq] at h
      exact Filter.Eventually.mono ((ih (x.out :: v)).mp h) fun i hi => ⟨_,hi⟩
    intro h
    let x := fun i => WitnessValue (D i) p (Fiber v i)
    refine ⟨LiftPoint U x,?_⟩
    apply (ih (x::v)).mpr
    exact Filter.Eventually.mono h fun i hi => (witness_value _ _ _).mp hi

end SparseFO
