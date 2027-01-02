module
public import SparseFO.ForgeFormula

@[expose] public section
open Function Finset
namespace SparseFO


open Encodable
variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G]

def forgeCount : Molds (countRows G) :=
  .op .times (.lit (Fintype.card G.tags)) (.power _)

def forgeDigit {p : Prog} (a : Molds p) (i : G.slots) : Molds (rowDigit G p i) :=
  .op .mod (.op .div (.op .mod a (.power _))
    ((BinJob.order G.slots).feed (f := fun e => Prog.toPower (e i).rev.val)
      fun e => Molds.power (e i).rev.val)) .size

def forgeDiag {p : Prog} (a : Molds p) : Molds (diagNumber G p) :=
  .op .cat (rankTree (k := Fintype.card G.slots) (fun _ => p) fun _ => a)
    (.op .times (.power _) ((BinJob.order G.tags).feed
      (f := fun e => Prog.lit (e G.desc.book.real).val) fun e => .lit (e G.desc.book.real).val))

def forgeTag {p : Prog} (a : Molds p) (f : G.tags → Prog) (b : ∀ i, Molds (f i)) :
    Molds (tagDispatch G p f) := by
  let g := fun i => (Prog.op .eq (rowQuotient G p) (.lit (fintypeEquivFin i).val)).andAlso (f i)
  refine Molds.any ((BinJob.dict G.tags).feed (f := fun l => Prog.onAll l g) ?_)
  intro l
  refine Molds.all g (fun i => Molds.both (.op .eq (.op .div a (.power _)) ?_) (b i)) l
  exact (BinJob.order G.tags).feed (f := fun e => Prog.lit (e i).val) fun e => .lit (e i).val

def digitChoice (p q : Prog) := Sum.elim (rowDigit G p) (rowDigit G q)

def forgeRegs {p q : Prog} (a : Molds p) (b : Molds q) (i : ℕ) : Molds (cellRegs G p q i) := by
  unfold cellRegs
  dsimp only
  split
  · next hi =>
    let j : Fin (Fintype.card (G.slots ⊕ G.slots)) := ⟨i,hi⟩
    refine ((BinJob.order (G.slots ⊕ G.slots)).map (fun e => e.symm j)).feed
      (f := digitChoice G p q) ?_
    rintro (x|x)
    · exact forgeDigit G a x
    exact forgeDigit G b x
  exact .lit 0

end SparseFO
