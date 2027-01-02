module
public import SparseFO.Feed

@[expose] public section
open Function Finset
namespace SparseFO


open Encodable
variable {A B : Type}

/-- Decoders have executable code for every integer, including failed
parses. This is stronger than the left inverse law for an encoding. -/
class ReadableKey (A : Type) [Encodable A] where
  parse (n : ℕ) : BinJob (decode (α := A) n)

def readKey (A : Type) [Encodable A] [ReadableKey A] := ReadableKey.parse (A := A)

instance readNatural : ReadableKey ℕ := ⟨fun n => .save (some n)⟩
instance readUnit : ReadableKey Unit := ⟨fun n => match n with
  | 0 => .save (some ())
  | _+1 => .save none⟩

instance readFin (k : ℕ) : ReadableKey (Fin k) where
  parse n := by
    unfold Fin.encodable
    rw [decode_ofEquiv]
    exact (BinJob.save (if h : n < k then some (⟨n,h⟩ : {i // i < k}) else none)).map _

variable [Encodable A] [ReadableKey A] [Encodable B] [ReadableKey B]

instance readOption : ReadableKey (Option A) where
  parse
    | 0 => .save (some none)
    | n+1 => (readKey A n).map (Option.map some)

def BinJob.parity (n : ℕ) : BinJob (n.bodd,n.div2) := ⟨.parity n,rfl⟩

instance readSum : ReadableKey (A ⊕ B) where
  parse n := by
    let t (j : ℕ) (b : Bool) : Option (A ⊕ B) :=
      if b then (decode j).map Sum.inr else (decode j).map Sum.inl
    refine BinJob.change ((BinJob.parity n).read (f := fun z => t z.2 z.1) fun z =>
      BinJob.fork (f := t z.2) z.1 fun
        | false => (readKey A z.2).map (Option.map Sum.inl)
        | true => (readKey B z.2).map (Option.map Sum.inr)) ?_
    change t n.div2 n.bodd = decodeSum n
    unfold decodeSum
    cases n.bodd <;> rfl

instance readPair : ReadableKey (A × B) where
  parse n := by
    rw [decode_prod_val]
    exact (BinJob.unzip n).read
      (f := fun z => (decode z.1).bind fun a => (decode z.2).map (Prod.mk a)) fun z =>
        (readKey A z.1).pair (readKey B z.2) fun x y => x.bind fun a => y.map (Prod.mk a)

def readListAt (A : Type) [Encodable A] [ReadableKey A] :
    (fuel n : ℕ) → n ≤ fuel → BinJob (decode (α := List A) n)
  | _,0,_ => by rw [decode_list_zero]; exact .save (some [])
  | 0,_+1,h => False.elim (by omega)
  | k+1,n+1,h => by
    rw [decode_list_succ]
    let e := BinJob.unzip n
    refine ⟨.read e.code fun z => if t : z.2 ≤ k then
      ((readKey A z.1).pair (readListAt A k z.2 t) (fun x y => (· :: ·) <$> x <*> y)).code
      else .save none,?_⟩
    rw [Feed.result,e.ok,dite_eq_left ((Nat.unpair_right_le n).trans (Nat.le_of_succ_le_succ h))]
    exact BinJob.ok _

instance readList : ReadableKey (List A) :=
  ⟨fun n => readListAt A n n le_rfl⟩

end SparseFO
