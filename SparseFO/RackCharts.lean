module
public import SparseFO.RackLogic

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {I A V P J X Y : Type}

structure CodeDeck (L : ℕ → Type) (I A : Type) where
  domain : I → RawCheck A
  equal : (TwoRoles → I) → RawCheck (TwoRoles × A)
  test : ∀ {n}, L n → (Fin n → I) → RawCheck (Fin n × A)

def InChart (R : I → (A → X) → Y → Prop) (t : V → I) (w : V × A → X) (v : V → Y) :=
  ∀ i, R (t i) (fun a => w (i,a)) (v i)

def AccurateOn (H : CountModel X) (R : I → (A → X) → Y → Prop) (t : V → I)
    (p : RawCheck (V × A)) (F : (V → Y) → Prop) :=
  ∀ f u v, InChart R t (Lookup H.point u ∘ f) v → (CodeSat H (p f) u ↔ F v)

structure GoodDeck (H : CountModel X) (d : CodeDeck L I A)
    (R : I → (A → X) → Y → Prop) (D : StructureOn L Y) : Prop where
  onto : ∀ y, ∃ i w, R i w y
  domain : ∀ i, Accurate H (d.domain i) (fun w => ∃ y, R i w y)
  equal : ∀ t, AccurateOn H R t (d.equal t) (fun v => v (.inl ()) = v (.inr ()))
  test : ∀ {n} (r : L n) t, AccurateOn H R t (d.test r t) (D n r)

def joinSides : (J ⊕ V) × A → (J × A) ⊕ (V × A)
  | (.inl i,a) => .inl (i,a)
  | (.inr i,a) => .inr (i,a)

variable [Fintype I] [Encodable I] [Fintype A] [Encodable A] (d : CodeDeck L I A)

attribute [local instance] Encodable.decidableEqOfEncodable

def deckBind [Fintype J] [Encodable J] (t : V → I)
    (p : (J ⊕ V → I) → RawCheck ((J ⊕ V) × A)) : RawCheck (V × A) :=
  rPick fun s : J → I => rBind (J := J × A) (rBoth
    (rAll fun j => fun f => d.domain (s j) (fun a => f (.inl (j,a))))
    (fun f => p (Sum.elim s t) (f ∘ joinSides)))

def deckCode : {P V : Type} → {p : RealFO L P V} → Wiring p → (P → Empty) →
    (V → I) → RawCheck (V × A)
  | _,_,_,@Wiring.eq _ _ _ i j,_,t => fun f =>
    d.equal (t ∘ AtTwo i j) (f ∘ Prod.map (AtTwo i j) id)
  | _,_,_,@Wiring.atom _ _ _ _ r g,_,t => fun f =>
    d.test r (t ∘ g) (f ∘ Prod.map g id)
  | _,_,_,@Wiring.mark _ _ _ i _,m,_ => (m i).elim
  | _,_,_,.neg w,m,t => rFlip (deckCode w m t)
  | _,_,_,.conj w u,m,t => rBoth (deckCode w m t) (deckCode u m t)
  | _,_,_,@Wiring.allOf _ _ _ J _ _ _ w,m,t => rAll (J := J) fun j => deckCode (w j) m t
  | _,_,_,@Wiring.ex _ _ _ J _ _ _ w,m,t => deckBind d (J := J) t (deckCode w m)
  | _,_,_,@Wiring.subst _ _ _ _ _ g h _ w,m,t => fun f =>
    deckCode w (m ∘ g) (t ∘ h) (f ∘ Prod.map h id)

def deckSentence {p : Bare L Empty} (w : Wiring p) :=
  deckCode d w Empty.elim Empty.elim (fun i => i.1.elim)

end SparseFO
