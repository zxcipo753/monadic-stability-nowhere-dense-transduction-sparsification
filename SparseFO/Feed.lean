module
public import SparseFO.MeasuredCompiler

@[expose] public section
open Function Finset
namespace SparseFO


/-- Front end of the tree writer. A table executes all its cells.
The ordinal operation constructs both directions of the finite order
by sorting keys, with room for a comparison and movement at every
ordered pair. Numbers use the unary cost convention. -/
inductive Feed : Type → Type 1 where
  | save {A : Type} (x : A) : Feed A
  | read {A B : Type} (arg : Feed A) (k : A → Feed B) : Feed B
  | unzip (n : ℕ) : Feed (ℕ × ℕ)
  | parity (n : ℕ) : Feed (Bool × ℕ)
  | order (I : Type) [Fintype I] [Encodable I] : Feed (I ≃ Fin (Fintype.card I))
  | cells {I : Type} [Fintype I] {B : I → Type} (v : ∀ i, Feed (B i)) : Feed (∀ i, B i)
  | branch {A : Type} (b : Bool) (k : Bool → Feed A) : Feed A

variable {A B C I : Type}

def Feed.result : {A : Type} → Feed A → A
  | _,.save v => v
  | _,.read a k => (k a.result).result
  | _,.unzip n => n.unpair
  | _,.parity n => (n.bodd,n.div2)
  | _,@Feed.order I t e => @Encodable.fintypeEquivFin I t e
  | _,@Feed.cells I _ _ v => fun i => (v i).result
  | _,.branch b k => (k b).result

def orderTraffic (I : Type) [Fintype I] [Encodable I] :=
  1 + ∑ i : I, (1 + ∑ j : I, (Encodable.encode i + Encodable.encode j + 4))

def Feed.ticks : {A : Type} → Feed A → ℕ
  | _,.save _ => 1
  | _,.read a k => 1 + a.ticks + (k a.result).ticks
  | _,.unzip n => (n+2)^3
  | _,.parity n => n+2
  | _,@Feed.order I t e => @orderTraffic I t e
  | _,@Feed.cells I _ _ v => 1 + ∑ i, (1 + (v i).ticks)
  | _,.branch b k => 1 + (k b).ticks

/-- The certificate is separate from the code being executed. -/
structure BinJob {A : Type} (v : A) where
  code : Feed A
  ok : code.result = v

variable {x : A} {y : B}

def BinJob.save (v : A) : BinJob v := ⟨.save v,rfl⟩

def BinJob.read (a : BinJob x) {f : A → B} (k : ∀ u, BinJob (f u)) : BinJob (f x) :=
  ⟨.read a.code (fun u => (k u).code),by rw [Feed.result,(k _).ok,a.ok]⟩

def BinJob.map (a : BinJob x) (f : A → B) : BinJob (f x) :=
  a.read fun u => .save (f u)

def BinJob.pair (a : BinJob x) (b : BinJob y) (f : A → B → C) : BinJob (f x y) :=
  a.read (f := fun i => f i y) fun i => b.map (f i)

def BinJob.change {z : A} (a : BinJob x) (e : x = z) : BinJob z :=
  ⟨a.code,a.ok.trans e⟩

def BinJob.cells [Fintype I] {D : I → Type} {v : ∀ i, D i} (t : ∀ i, BinJob (v i)) : BinJob v :=
  ⟨.cells (fun i => (t i).code),funext fun i => (t i).ok⟩

def BinJob.order (I : Type) [Fintype I] [Encodable I] :
    BinJob (Encodable.fintypeEquivFin (α := I)) := ⟨.order I,rfl⟩

def BinJob.unzip (n : ℕ) : BinJob n.unpair := ⟨.unzip n,rfl⟩

def BinJob.dict (I : Type) [Fintype I] [Encodable I] : BinJob (dictionary I) :=
  (BinJob.order I).read (f := fun e => List.ofFn e.symm) fun e =>
    (BinJob.cells (v := fun i => e.symm i) fun _ => .save _).map List.ofFn

def BinJob.fork {f : Bool → A} (b : Bool) (k : ∀ u, BinJob (f u)) : BinJob (f b) :=
  ⟨.branch b (fun u => (k u).code),(k b).ok⟩

def BinJob.list (f : I → A) (t : ∀ i, BinJob (f i)) : (l : List I) → BinJob (l.map f)
  | [] => .save []
  | i::l => (t i).pair (BinJob.list f t l) List.cons

def BinJob.line {n : ℕ} (f : Fin n → A) (t : ∀ i, BinJob (f i)) : BinJob (List.ofFn f) :=
  (BinJob.cells (v := f) t).map List.ofFn

theorem feed_nonzero (p : Feed A) : 0 < p.ticks := by
  cases p <;> rw [Feed.ticks]
  all_goals first | positivity | unfold orderTraffic; positivity

end SparseFO
