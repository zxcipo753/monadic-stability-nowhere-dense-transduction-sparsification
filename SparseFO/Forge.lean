module
public import SparseFO.Feed

@[expose] public section
open Function Finset
namespace SparseFO


/-- Constructors of the output language, intermediate trees, and reads
from the numerical front end. No instruction returns a supplied tree. -/
inductive Forge where
  | lit (n : ℕ)
  | arg (n : ℕ)
  | size
  | op (o : WordOp) (p q : Forge)
  | branch (t p q : Forge)
  | collect (p q : Forge)
  | run (p : Forge) (k : Prog → Forge)
  | read {I : Type} (p : Feed I) (k : I → Forge)

def Forge.tree : Forge → Prog
  | .lit n => .lit n
  | .arg n => .arg n
  | .size => .size
  | .op o p q => .op o p.tree q.tree
  | .branch t p q => .branch t.tree p.tree q.tree
  | .collect p q => .collect p.tree q.tree
  | .run p k => (k p.tree).tree
  | .read p k => (k p.result).tree

def Forge.moves : Forge → ℕ
  | .lit n | .arg n => n+2
  | .size => 1
  | .op _ p q | .collect p q => 1+p.moves+q.moves
  | .branch t p q => 1+t.moves+p.moves+q.moves
  | .run p k => 1+p.moves+(k p.tree).moves
  | .read p k => 1+p.ticks+(k p.result).moves

structure Molds (p : Prog) where
  code : Forge
  ok : code.tree = p

variable {p q t : Prog} {A : Type}

def Molds.lit (n : ℕ) : Molds (.lit n) := ⟨.lit n,rfl⟩
def Molds.arg (n : ℕ) : Molds (.arg n) := ⟨.arg n,rfl⟩
def Molds.size : Molds .size := ⟨.size,rfl⟩

def Molds.op (o : WordOp) (a : Molds p) (b : Molds q) : Molds (.op o p q) :=
  ⟨.op o a.code b.code,by rw [Forge.tree,a.ok,b.ok]⟩

def Molds.collect (a : Molds p) (b : Molds q) : Molds (.collect p q) :=
  ⟨.collect a.code b.code,by rw [Forge.tree,a.ok,b.ok]⟩

def Molds.branch (e : Molds t) (a : Molds p) (b : Molds q) : Molds (.branch t p q) :=
  ⟨.branch e.code a.code b.code,by rw [Forge.tree,e.ok,a.ok,b.ok]⟩

def Molds.run (a : Molds p) {f : Prog → Prog} (k : ∀ u, Molds (f u)) : Molds (f p) :=
  ⟨.run a.code (fun u => (k u).code),by rw [Forge.tree,(k _).ok,a.ok]⟩

def BinJob.feed {i : A} (a : BinJob i) {f : A → Prog} (k : ∀ u, Molds (f u)) : Molds (f i) :=
  ⟨.read a.code (fun u => (k u).code),by rw [Forge.tree,(k _).ok,a.ok]⟩

def Molds.any (a : Molds p) : Molds p.any := .op .existsBit a (.lit 0)
def Molds.compl (a : Molds p) : Molds p.compl := .op .neg a (.lit 0)
def Molds.both (a : Molds p) (b : Molds q) : Molds (p.andAlso q) := .op .both a b
def Molds.flag (v : Bool) : Molds (Prog.flag v) := .op .eq (.lit 1) (.lit v.toNat)

def Molds.all (f : A → Prog) (b : ∀ i, Molds (f i)) :
    (l : List A) → Molds (Prog.onAll l f)
  | [] => .lit 0
  | i::l => .op .cat (b i) (Molds.all f b l)

def Molds.power : (n : ℕ) → Molds (Prog.toPower n)
  | 0 => .lit 1
  | n+1 => .op .times (Molds.power n) .size

end SparseFO
