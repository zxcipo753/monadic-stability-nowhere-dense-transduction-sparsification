module
public import SparseFO.FeedFormula

@[expose] public section
open Function Finset
namespace SparseFO


/-- Dependent records stored by the parser. The low instruction reads an
ordinary, type-erased field using the numerical front end. -/
inductive RecordFeed : Type 1 → Type 2 where
  | store {A : Type 1} (x : A) : RecordFeed A
  | low {I : Type} {A : Type 1} (p : Feed I) (k : I → RecordFeed A) : RecordFeed A
  | take {A B : Type 1} (p : RecordFeed A) (k : A → RecordFeed B) : RecordFeed B
  | family {I : Type} [Fintype I] {A : I → Type 1} (p : ∀ i, RecordFeed (A i)) : RecordFeed (∀ i, A i)

def RecordFeed.value : {A : Type 1} → RecordFeed A → A
  | _,.store x => x
  | _,.low p k => (k p.result).value
  | _,.take p k => (k p.value).value
  | _,@RecordFeed.family _ _ _ p => fun i => (p i).value

def RecordFeed.ticks : {A : Type 1} → RecordFeed A → ℕ
  | _,.store _ => 1
  | _,.low p k => 1 + p.ticks + (k p.result).ticks
  | _,.take p k => 1 + p.ticks + (k p.value).ticks
  | _,@RecordFeed.family _ _ _ p => 1 + ∑ i, (1 + (p i).ticks)

structure Stock {A : Type 1} (v : A) where
  code : RecordFeed A
  ok : code.value = v

variable {A B C : Type 1} {I : Type} {a : A} {b : B} {i : I}

def Stock.store (v : A) : Stock v := ⟨.store v,rfl⟩

def BinJob.openField (p : BinJob i) {f : I → A} (k : ∀ j, Stock (f j)) : Stock (f i) :=
  ⟨.low p.code (fun j => (k j).code),by rw [RecordFeed.value,(k _).ok,p.ok]⟩

def BinJob.raise (p : BinJob i) (f : I → A) : Stock (f i) :=
  p.openField fun j => .store (f j)

def Stock.read (p : Stock a) {f : A → B} (k : ∀ j, Stock (f j)) : Stock (f a) :=
  ⟨.take p.code (fun j => (k j).code),by rw [RecordFeed.value,(k _).ok,p.ok]⟩

def Stock.map (p : Stock a) (f : A → B) : Stock (f a) :=
  p.read fun j => .store (f j)

def Stock.pair (p : Stock a) (q : Stock b) (f : A → B → C) : Stock (f a b) :=
  p.read (f := fun x => f x b) fun x => q.map (f x)

def Stock.family [Fintype I] {D : I → Type 1} {v : ∀ j, D j} (p : ∀ j, Stock (v j)) : Stock v :=
  ⟨.family (fun j => (p j).code),funext fun j => (p j).ok⟩

def Stock.change {v : A} (p : Stock a) (e : a = v) : Stock v :=
  ⟨p.code,p.ok.trans e⟩

/-- Variable blocks in the written language use no marks. -/
instance emptyReadable : ReadableKey Empty where
  parse _ := .save none

@[instance_reducible] def canonicalIndex {I : Type} {m : ℕ} (e : I ≃ Fin m) := Encodable.ofEquiv _ e

@[instance_reducible] def canonicalReader {I : Type} {m : ℕ} (e : I ≃ Fin m) :
    @ReadableKey I (canonicalIndex e) := by
  letI := canonicalIndex e
  refine ⟨fun n => ?_⟩
  exact BinJob.change ((readKey (Fin m) n).map (Option.map e.symm))
    (Encodable.decode_ofEquiv e n).symm

end SparseFO
