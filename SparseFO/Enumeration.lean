module
public import SparseFO.Ground

@[expose] public section
open Encodable
namespace SparseFO

/-- A depth field lets the decoder use primitive recursion even on malformed inputs. -/
abbrev FormData := ℕ × ℕ × ℕ × List ℕ
def FormNumber : FormulaCode → ℕ
  | .eq i j => encode ((0,i,j,[]) : FormData)
  | .rel i l => encode ((1,i,0,l) : FormData)
  | .bind i l p => encode ((2,i,FormNumber p,l) : FormData)
  | .neg p => encode ((3,FormNumber p,0,[]) : FormData)
  | .both p q => encode ((4,FormNumber p,FormNumber q,[]) : FormData)
  | .ex p => encode ((5,FormNumber p,0,[]) : FormData)

def FormDepth : FormulaCode → ℕ
  | .neg p | .ex p | .bind _ _ p => FormDepth p + 1
  | .both p q => max (FormDepth p) (FormDepth q) + 1
  | _ => 1

def FormRead : ℕ → ℕ → Option FormulaCode
  | 0,_ => none
  | d+1,n => match (decode n : Option FormData) with
    | some (0,i,j,_) => some (.eq i j)
    | some (1,i,_,l) => some (.rel i l)
    | some (2,i,j,l) => (FormRead d j).map (.bind i l)
    | some (3,i,_,_) => (FormRead d i).map .neg
    | some (4,i,j,_) => (FormRead d i).bind fun p => (FormRead d j).map (.both p)
    | some (5,i,_,_) => (FormRead d i).map .ex
    | _ => none

theorem read_formula (p : FormulaCode) (d : ℕ) (h : FormDepth p ≤ d) :
    FormRead d (FormNumber p) = some p := by
  induction p generalizing d with
  | eq | rel =>
    cases d with
    | zero => simp [FormDepth] at h
    | succ d => rw [FormNumber,FormRead,encodek]; rfl
  | both p q ih jh =>
    cases d with
    | zero => simp [FormDepth] at h
    | succ d =>
      simp only [FormDepth,Nat.succ_le_succ_iff,max_le_iff] at h
      rw [FormNumber,FormRead,encodek]
      simp [ih d h.1,jh d h.2]
  | bind _ _ p ih | neg p ih | ex p ih =>
    cases d with
    | zero => simp [FormDepth] at h
    | succ d =>
      simp only [FormDepth,Nat.succ_le_succ_iff] at h
      rw [FormNumber,FormRead,encodek]
      simp [ih d h]

instance : Encodable FormulaCode :=
  Encodable.ofLeftInjection (fun p => (FormDepth p,FormNumber p))
    (fun x => FormRead x.1 x.2) (fun p => read_formula p _ le_rfl)

abbrev TermData := ℕ × ℕ × ℕ

def TermNumber : Ground → ℕ
  | .seed => encode ((0,0,0) : TermData)
  | .pair a t => encode ((1,TermNumber a,TermNumber t) : TermData)
  | .call f t => encode ((2,encode f,TermNumber t) : TermData)

def TermDepth : Ground → ℕ
  | .seed => 1
  | .pair a t => max (TermDepth a) (TermDepth t) + 1
  | .call _ t => TermDepth t + 1

def TermRead : ℕ → ℕ → Option Ground
  | 0,_ => none
  | d+1,n => match (decode n : Option TermData) with
    | some (0,_,_) => some .seed
    | some (1,i,j) => (TermRead d i).bind fun a => (TermRead d j).map (.pair a)
    | some (2,i,j) => (decode i : Option FunctionName).bind fun f => (TermRead d j).map (.call f)
    | _ => none

theorem read_term (p : Ground) (d : ℕ) (h : TermDepth p ≤ d) :
    TermRead d (TermNumber p) = some p := by
  induction p generalizing d with
  | seed =>
    cases d with
    | zero => simp [TermDepth] at h
    | succ d => rw [TermNumber,TermRead,encodek]; rfl
  | pair a t ih jh =>
    cases d with
    | zero => simp [TermDepth] at h
    | succ d =>
      simp only [TermDepth,Nat.succ_le_succ_iff,max_le_iff] at h
      rw [TermNumber,TermRead,encodek]
      simp [ih d h.1,jh d h.2]
  | call f t ih =>
    cases d with
    | zero => simp [TermDepth] at h
    | succ d =>
      simp only [TermDepth,Nat.succ_le_succ_iff] at h
      rw [TermNumber,TermRead,encodek]
      simp [encodek,ih d h]

instance : Encodable Ground :=
  Encodable.ofLeftInjection (fun t => (TermDepth t,TermNumber t))
    (fun x => TermRead x.1 x.2) (fun t => read_term t _ le_rfl)

abbrev RuleData := ℕ ⊕ Ground ⊕ (Ground × Ground) ⊕ (Ground × Ground × Ground) ⊕
  (FunctionName × List Ground × List Ground) ⊕ (ℕ × List Ground × List Ground) ⊕
  (FormulaCode × List Ground) ⊕ (FormulaCode × List Ground × Ground)

def RuleWrite : InstanceCode → RuleData
  | .input i => .inl i
  | .refl t => .inr (.inl t)
  | .flip x y => .inr (.inr (.inl (x,y)))
  | .chain x y z => .inr (.inr (.inr (.inl (x,y,z))))
  | .func f l r => .inr (.inr (.inr (.inr (.inl (f,l,r)))))
  | .pred f l r => .inr (.inr (.inr (.inr (.inr (.inl (f,l,r))))))
  | .step p v => .inr (.inr (.inr (.inr (.inr (.inr (.inl (p,v)))))))
  | .witness p v x => .inr (.inr (.inr (.inr (.inr (.inr (.inr (p,v,x)))))))

def RuleRead : RuleData → InstanceCode
  | .inl i => .input i
  | .inr (.inl t) => .refl t
  | .inr (.inr (.inl (x,y))) => .flip x y
  | .inr (.inr (.inr (.inl (x,y,z)))) => .chain x y z
  | .inr (.inr (.inr (.inr (.inl (f,l,r))))) => .func f l r
  | .inr (.inr (.inr (.inr (.inr (.inl (f,l,r)))))) => .pred f l r
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (p,v))))))) => .step p v
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (p,v,x))))))) => .witness p v x

instance : Encodable InstanceCode :=
  Encodable.ofLeftInjection RuleWrite (fun x => some (RuleRead x)) (by intro i; cases i <;> rfl)

end SparseFO
