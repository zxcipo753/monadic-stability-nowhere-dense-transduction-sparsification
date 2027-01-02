module
public import SparseFO.PanelTraffic
public import SparseFO.TrailAccounting

@[expose] public section
open Function Finset
namespace SparseFO
universe u v w

/-- A command reads a word, writes a record, or invokes a typed graph
routine. Each graph routine uses its own input-dependent access count.
The memory size is the ambient number of vertices. -/
inductive PressOp (n : ℕ) : Type → Type 1 where
  | put : PressOp n Unit
  | bit (a : BitStore) (i j : ℕ) : PressOp n Bool
  | near (a : SiteData n) (r : ℕ) (x y : Fin n) : PressOp n Bool
  | site (g d : BitStore) (p : SiteOp) : PressOp n (SiteData n)
  | order (g d : BitStore) (r : ℕ) : PressOp n (List (List (Fin n)))

variable {n : ℕ} {X : Type}

def PressOp.read : {X : Type} → PressOp n X → X
  | _,.put => ()
  | _,.bit a i j => readStore a i j
  | _,.near a r x y => a.bit r x y
  | _,.site g d p => p.eval n g d
  | _,.order g d r => traceBlocks n g d r

noncomputable def PressOp.price : {X : Type} → PressOp n X → ℕ
  | _,.put | _,.bit .. | _,.near .. => 1
  | _,.site g d p => p.steps n g d + 1
  | _,.order g d r => listOrderVisits n g d r + 1

/-- The continuation receives the value read, never the charge.
In particular, no test can branch on an asymptotic bound. -/
inductive Press (n : ℕ) (A : Type u) : Type (max u 1) where
  | endJob (a : A)
  | issue {X : Type} (op : PressOp n X) (cont : X → Press n A)

variable {A : Type u} {B : Type v} {C : Type w}

def Press.thenDo (a : Press n A) (k : A → Press n B) : Press n B :=
  match a with
  | .endJob x => k x
  | .issue op f => .issue op fun x => (f x).thenDo k

def Press.out : Press n A → A
  | .endJob a => a
  | .issue op f => (f op.read).out

noncomputable def Press.cost : Press n A → ℕ
  | .endJob _ => 0
  | .issue op f => op.price + (f op.read).cost

theorem press_result (a : Press n A) (k : A → Press n B) :
    (a.thenDo k).out = (k a.out).out := by
  induction a with
  | endJob => rfl
  | issue op f ih => exact ih op.read

theorem press_cost (a : Press n A) (k : A → Press n B) :
    (a.thenDo k).cost = a.cost + (k a.out).cost := by
  induction a with
  | endJob => exact (zero_add _).symm
  | issue op f ih => rw [Press.thenDo,Press.cost,ih,Press.cost,Press.out,add_assoc]

def readOp (p : PressOp n X) : Press n X := .issue p .endJob

def deposit (a : A) : Press n A := .issue .put fun _ => .endJob a

theorem op_read (p : PressOp n X) : (readOp p).out = p.read := rfl
theorem op_cost (p : PressOp n X) : (readOp p).cost = p.price := Nat.add_zero _
theorem put_read (a : A) : (deposit (n := n) a).out = a := rfl
theorem put_cost (a : A) : (deposit (n := n) a).cost = 1 := rfl

def Press.join (a : Press n A) (b : Press n B) (f : A → B → C) : Press n C :=
  a.thenDo fun x => b.thenDo fun y => deposit (f x y)

theorem join_result (a : Press n A) (b : Press n B) (f : A → B → C) :
    (a.join b f).out = f a.out b.out := by simp only [Press.join,press_result,put_read]

theorem join_cost (a : Press n A) (b : Press n B) (f : A → B → C) :
    (a.join b f).cost = a.cost + b.cost + 1 := by
  simp only [Press.join,press_cost,put_cost,add_assoc]

def spool (f : X → Press n A) : List X → Press n (List A)
  | [] => deposit []
  | i::l => (f i).join (spool f l) List.cons

theorem spool_result (f : X → Press n A) (l : List X) :
    (spool f l).out = l.map (fun i => (f i).out) := by
  induction l with
  | nil => rfl
  | cons i l h => rw [spool,join_result,h,List.map_cons]

theorem spool_cost (f : X → Press n A) (l : List X) :
    (spool f l).cost = (l.map (fun i => (f i).cost+1)).sum + 1 := by
  induction l with
  | nil => rfl
  | cons i l h => rw [spool,join_cost,h,List.map_cons,List.sum_cons]; omega

theorem spool_bound (f : X → Press n A) (l : List X) {d : ℕ}
    (h : ∀ i, (f i).cost ≤ d) : (spool f l).cost ≤ (d+1)*l.length+1 := by
  rw [spool_cost]
  exact Nat.succ_le_succ (linear_visits l _ _ fun i => Nat.succ_le_succ (h i))

/-- An indexed bank is filled in numerical order. Tabulation stores
every entry, including unused columns. -/
def fillBank : {m : ℕ} → (Fin m → Press n A) → Press n (Fin m → A)
  | 0,_ => deposit Fin.elim0
  | m+1,f => (f 0).join (fillBank (m := m) fun i => f i.succ) (fun a l => Fin.cons a l)

theorem bank_result {m : ℕ} (f : Fin m → Press n A) :
    (fillBank f).out = fun i => (f i).out := by
  induction m with
  | zero => funext i; exact i.elim0
  | succ m ih =>
    rw [fillBank,join_result,ih]
    funext i
    cases i using Fin.cases <;> simp

theorem bank_cost {m : ℕ} (f : Fin m → Press n A) :
    (fillBank f).cost = (∑ i, ((f i).cost+1))+1 := by
  induction m with
  | zero => simp [fillBank,put_cost]
  | succ m ih => rw [fillBank,join_cost,ih,Fin.sum_univ_succ]; omega

end SparseFO
