module
public import SparseFO.CompilerSearch

@[expose] public section
open Function
namespace SparseFO
variable {X : Type}

/-- Finite numbered input. The point provides the value for out of scope
indices. All relation queries go through the Boolean table. -/
structure FiniteTable (X : Type) where
  point : X
  data : List X
  complete : ∀ x, x ∈ data
  nodup : data.Nodup
  table : ℕ → List X → Bool

def TableModel (H : FiniteTable X) : CountModel X where
  point := H.point
  func _ _ := H.point
  pred i a := H.table i a = true

def ScanValues : List (Bool × ℕ) → Bool × ℕ
  | [] => (false,0)
  | (b,t)::r =>
    let z := ScanValues r
    (b || z.1,t + z.2)

theorem scan_values (l : List X) (f : X → Bool × ℕ) :
    (ScanValues (l.map f)).1 = true ↔ ∃ x ∈ l, (f x).1 = true := by
  induction l with
  | nil => simp [ScanValues]
  | cons x l ih =>
    rw [List.map_cons,ScanValues]
    simp only [Bool.or_eq_true,ih,List.mem_cons]
    constructor
    · rintro (h|⟨y,e,t⟩)
      · exact ⟨x,.inl rfl,h⟩
      exact ⟨y,.inr e,t⟩
    rintro ⟨y,rfl|e,t⟩
    · exact .inl t
    exact .inr ⟨_,e,t⟩

theorem scan_cost (l : List X) (f : X → Bool × ℕ) (b : ℕ)
    (h : ∀ x, (f x).2 ≤ b) : (ScanValues (l.map f)).2 ≤ l.length * b := by
  induction l with
  | nil => simp [ScanValues]
  | cons x l ih =>
    rw [List.map_cons,ScanValues,List.length_cons,Nat.succ_mul,Nat.add_comm _ b]
    exact Nat.add_le_add (h x) ih

/-- The second component counts visited formula nodes, including every
instance of the body of a quantifier. No short-circuiting is required. -/
def CheckCode [DecidableEq X] (H : FiniteTable X) : FormulaCode → List X → Bool × ℕ
  | .eq i j,v => (decide (Lookup H.point v i = Lookup H.point v j),1)
  | .rel r l,v => (H.table r (ArgsAt H.point v l),1)
  | .bind _ _ p,v =>
    let r := CheckCode H p (H.point::v)
    (r.1,r.2+1)
  | .neg p,v =>
    let r := CheckCode H p v
    (!r.1,r.2+1)
  | .both p q,v =>
    let r := CheckCode H p v
    let s := CheckCode H q v
    (r.1 && s.1,r.2+s.2+1)
  | .ex p,v =>
    let r := ScanValues (H.data.map fun x => CheckCode H p (x::v))
    (r.1,r.2+1)

def FormWeight : FormulaCode → ℕ
  | .neg p | .ex p | .bind _ _ p => FormWeight p + 1
  | .both p q => FormWeight p + FormWeight q + 1
  | _ => 1

def QuantDepth : FormulaCode → ℕ
  | .neg p | .bind _ _ p => QuantDepth p
  | .ex p => QuantDepth p + 1
  | .both p q => max (QuantDepth p) (QuantDepth q)
  | _ => 0

variable [DecidableEq X]
theorem check_code (H : FiniteTable X) (p : FormulaCode) (v : List X) :
    (CheckCode H p v).1 = true ↔ CodeSat (TableModel H) p v := by
  induction p generalizing v with
  | eq => exact decide_eq_true_iff
  | rel => exact Iff.rfl
  | bind _ _ _ ih => exact ih (H.point::v)
  | both p q ih jh => exact Bool.and_eq_true_iff.trans (and_congr (ih _) (jh _))
  | neg p ih =>
    rw [CheckCode,CodeSat,← ih]
    cases CheckCode H p v with | mk b t => cases b <;> simp
  | ex p ih =>
    rw [CheckCode,CodeSat]
    apply (scan_values _ _).trans
    exact ⟨fun ⟨x,_,e⟩ => ⟨x,(ih _).mp e⟩,fun ⟨x,e⟩ => ⟨x,H.complete x,(ih _).mpr e⟩⟩

theorem check_cost (H : FiniteTable X) (p : FormulaCode) (v : List X) :
    (CheckCode H p v).2 ≤ FormWeight p * (H.data.length+1)^QuantDepth p := by
  have pos (d : ℕ) : 1 ≤ (H.data.length+1)^d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  induction p generalizing v with
  | eq | rel => simp [CheckCode,FormWeight,QuantDepth]
  | bind _ _ p ih | neg p ih =>
    rw [CheckCode,FormWeight,QuantDepth,Nat.succ_mul]
    exact Nat.add_le_add (ih _) (pos _)
  | both p q ih jh =>
    rw [CheckCode,FormWeight,QuantDepth,Nat.succ_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add
      ((ih _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))))
      ((jh _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))))
      (pos _)
  | ex p ih =>
    rw [CheckCode,FormWeight,QuantDepth,Nat.succ_mul]
    apply Nat.add_le_add _ (pos _)
    apply le_trans (scan_cost H.data _ _ (fun x => ih (x::v)))
    rw [pow_succ,Nat.mul_comm H.data.length,← Nat.mul_assoc (FormWeight p)]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)

variable {L : ℕ → Type} [Finite (PositiveSymbols L)]

noncomputable def SearchCode (c : SymbolIndex L) (S : ℕ → SchemeData L) (i : ℕ) :=
  ClosedCode c (LocalOK (S i).desc)

def TableScan (H : FiniteTable X) (p : ℕ → FormulaCode) :=
  ScanIndex (fun i => (CheckCode H (p i) []).1)

theorem table_scan_halts (H : FiniteTable X) (c : SymbolIndex L)
    (S : ℕ → SchemeData L) {w : ℕ} (a : Fits L w)
    (covers : ∀ n, ∃ i, S i = ProductScheme a n) :
    ∃ j, FirstPass S (DecodedModel c (TableModel H)) j ∧
      ∀ s > j, TableScan H (SearchCode c S) s = some j := by
  let _ : Finite X := Finite.of_surjective (fun i : Fin H.data.length => H.data.get i)
    (fun x => List.mem_iff_get.mp (H.complete x))
  apply scan_halts S a covers
  intro i
  exact (check_code H _ _).trans (closed_code _ _ _)

end SparseFO
