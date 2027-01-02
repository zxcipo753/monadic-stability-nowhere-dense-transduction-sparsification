module
public import SparseFO.FeedNumbers

@[expose] public section
open Function Finset
namespace SparseFO


open Encodable
variable {A I : Type} [Encodable A] [ReadableKey A]

def lengthJob {B : Type} : (v : List B) → BinJob v.length
  | [] => .save 0
  | _::v => (lengthJob v).map Nat.succ

def vectorJob (k : ℕ) (l : List A) : BinJob
    (if h : l.length = k then some (⟨l,h⟩ : List.Vector A k) else none) := by
  refine ⟨.read (lengthJob l).code (fun j =>
    .save (if j = k then if t : l.length = k then some ⟨l,t⟩ else none else none)),?_⟩
  rw [Feed.result,(lengthJob l).ok]
  split <;> simp_all [Feed.result]

def readVector (k n : ℕ) : BinJob (decode (α := List.Vector A k) n) :=
  (readKey (List A) n).read
    (f := fun v => v.bind fun l =>
      if h : l.length = k then some (⟨l,h⟩ : List.Vector A k) else none) fun
    | none => .save none
    | some l => vectorJob k l

def readPlain (k n : ℕ) :
    BinJob (@decode (Fin k → A) (@finArrow A _ k) n) := by
  unfold finArrow
  rw [decode_ofEquiv]
  exact (readVector (A := A) k n).map (Option.map _)

instance readColumn (k : ℕ) : ReadableKey (Σ _ : Fin k, A) where
  parse n := by
    rw [decode_sigma_val]
    exact (BinJob.unzip n).read
      (f := fun z => (decode z.1).bind fun i => (decode z.2).map (Sigma.mk i)) fun z =>
        (readKey (Fin k) z.1).pair (readKey A z.2) fun x y => x.bind fun a => y.map (Sigma.mk a)

def testColumn {k : ℕ} (v : Fin k → Σ _ : Fin k, A) :=
  if h : ∀ i, (v i).1 = i then some (⟨v,h⟩ : {u : Fin k → Σ _ : Fin k, A // ∀ i, (u i).1 = i})
  else none

def checkColumn {k : ℕ} (v : Fin k → Σ _ : Fin k, A) : BinJob (testColumn v) :=
  (BinJob.cells (v := v) fun i => .save (v i)).map testColumn

def loadColumn (k n : ℕ) :=
  (readPlain (A := Σ _ : Fin k, A) k n).read (f := fun x => x.bind testColumn)
    fun
    | none => .save none
    | some v => checkColumn v

instance readFinArrow (k : ℕ) : ReadableKey (Fin k → A) where
  parse n := by
    let E := Equiv.piEquivSubtypeSigma (Fin k) (fun _ => A)
    refine BinJob.change ((loadColumn (A := A) k n).map (Option.map E.symm)) ?_
    let _ : Encodable (Fin k → Σ _ : Fin k, A) := @finArrow _ _ k
    exact (decode_ofEquiv E n).symm

instance (priority := 900) readArrow [Fintype I] [Encodable I] : ReadableKey (I → A) where
  parse n := by
    unfold fintypeArrowOfEncodable
    rw [decode_ofEquiv]
    exact (BinJob.order I).pair (readKey (Fin (Fintype.card I) → A) n)
      (fun e u => u.map (Equiv.arrowCongr e (Equiv.refl A)).symm)

end SparseFO
