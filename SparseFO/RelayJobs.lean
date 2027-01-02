module
public import SparseFO.RelayStep

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} {T P I : Type} {n k : ℕ}

def renamedRead (P : Type) : {n k : ℕ} → (v : Fin k → Fin n) → (p : GraphQuestion T k) →
    BinJob (Recolor (Sum.inl : T → T ⊕ P) (shiftQuery v p))
  | _,_,v,.eq i j => .save (Sentence.eq (v i) (v j))
  | _,_,v,.unary u i => .save (Sentence.unary (Sum.inl (β := P) u) (v i))
  | _,_,v,.binary b i j => .save (Sentence.binary b (v i) (v j))
  | _,_,_,.bit e => e.elim
  | _,_,v,.neg p => (renamedRead P v p).map Sentence.neg
  | _,_,v,.conj p q => (renamedRead P v p).pair (renamedRead P v q) Sentence.conj
  | _,_,v,.ex p => (renamedRead P (Fin.cons 0 (Fin.succ ∘ v)) p).map Sentence.ex

def relayList (f : I → GraphQuestion T n) (a : ∀ i, BinJob (f i)) :
    (l : List I) → BinJob (Conjoin f l)
  | [] => .save _
  | i::l => (a i).pair (relayList f a l) Sentence.conj

variable (R : GraphReader L T)

def relayBlock : (j : ℕ) → {p : GraphQuestion (T ⊕ P) (n+j)} →
    BinJob p → BinJob (bindFront R j p)
  | 0,_,q => q
  | j+1,_,q =>
    let guardCode : BinJob (domainCode R P (n+j)) :=
      renamedRead P (fun _ => 0) R.domain
    relayBlock j ((guardCode.pair q Sentence.conj).map Sentence.ex)

def relayJob : {J V : Type} → {p : RealFO L J V} → (d : Wiring p) → (g : J → P) →
    {n : ℕ} → (b : V → Fin n) → BinJob (relay R d g b)
  | _,_,_,@Wiring.eq _ _ _ i j,_,_,b => .save (Sentence.eq (b i) (b j))
  | _,_,_,@Wiring.mark _ _ _ i j,g,_,b => .save (Sentence.unary (Sum.inr (α := T) (g i)) (b j))
  | _,_,_,@Wiring.atom _ _ _ _ r f,_,_,b => renamedRead P (b ∘ f) (R.read _ r)
  | _,_,_,.neg d,g,_,b => (relayJob d g b).map Sentence.neg
  | _,_,_,.conj d e,g,_,b => (relayJob d g b).pair (relayJob e g b) Sentence.conj
  | _,_,_,@Wiring.allOf _ _ _ A _ _ _ d,g,_,b =>
    (BinJob.dict A).read (f := Conjoin (fun i => relay R (d i) g b))
      (relayList _ fun i => relayJob (d i) g b)
  | _,_,_,@Wiring.ex _ _ _ A _ _ _ d,g,n,b =>
    (BinJob.order A).read
      (f := fun e => bindFront R (Fintype.card A)
        (relay R d g (frontSlots n _ ∘ Sum.map e b))) fun e =>
      relayBlock R _ (relayJob d g (frontSlots n _ ∘ Sum.map e b))
  | _,_,_,@Wiring.subst _ _ _ _ _ u v _ d,g,_,b => (relayJob d (g ∘ u) (b ∘ v)).map id

end SparseFO
