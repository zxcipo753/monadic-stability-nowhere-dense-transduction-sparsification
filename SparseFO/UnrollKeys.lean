module
public import SparseFO.FileGeneration

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {m w : ℕ} {α : Type}

def stagedOr (u v : Request L m) : Request L m := .neg (.both (.neg u) (.neg v))

def unrollAny (f : α → Request L m × ℕ) : List α → Request L m × ℕ
  | [] => (reqLit false,0)
  | i::l =>
    let a := f i
    let b := unrollAny f l
    (stagedOr a.1 b.1,a.2 + b.2)

theorem unroll_any (f : α → Request L m × ℕ) (l : List α) :
    (unrollAny f l).1 = reqAny (fun i => (f i).1) l ∧
    (unrollAny f l).2 = (l.map fun i => (f i).2).sum := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih => simp only [unrollAny,stagedOr,reqAny,List.map_cons,List.sum_cons,ih.1,ih.2,and_self]

variable (c : SymbolIndex L)

def keyLines (l : List (TapeKey L m)) := l.map fun k => packLine c (k,false)

def unrollKeys (r : ℕ) (u : List (Fin m)) : List (TapeKey L m) → Request L m × ℕ
  | [] => (reqLit false,1)
  | k::l =>
    let a := compareDigits (c k.1) r
    let b := compareFields (List.ofFn k.2) u
    let f := if a.1 && b.1 then reqField k.1 k.2 else reqLit false
    let g := unrollKeys r u l
    (stagedOr f g.1,a.2+b.2+g.2+6)

theorem unroll_keys (r : ℕ) (u : List (Fin m)) (l : List (TapeKey L m)) :
    (unrollKeys c r u l).1 = reqAny (reqKey c r u) l ∧
    (unrollKeys c r u l).2 = (tapeRead r u (keyLines c l)).2 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons k l ih =>
    simp only [unrollKeys,stagedOr,reqAny,reqKey,ih.1,ih.2,keyLines,List.map_cons,
      packLine,tapeRead,Bool.and_eq_true,(compare_digits _ _).1,(compare_fields _ _).1,and_self]

variable [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]

theorem key_lines (a : Fits L w) (m : ℕ) :
    tapeSpace (keyLines c (inputKeys L m)) ≤ (recordsBound c w).atSize m := by
  rw [tapeSpace,keyLines,List.map_map]
  exact loops_plus ((list_ceiling _ _ _ (fun k => line_bound c a (k,false))).trans
    (loops_times (keys_bound a m) le_rfl)) (loops_fixed _ _)

end SparseFO
