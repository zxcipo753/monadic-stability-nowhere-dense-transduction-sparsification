module
public import SparseFO.WordFormula
public import SparseFO.ZContracts

@[expose] public section
open Function Finset
namespace SparseFO
open Encodable
variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G]
  {m : ℕ} {v : List ℕ} {d : BitFiles}

def countRows := Prog.op .times (.lit (Fintype.card G.tags)) (Prog.toPower (Fintype.card G.slots))

theorem count_rows : ((countRows G).eval m d v).length = rowTotal G m := by
  rw [countRows,Prog.eval,Prog.eval,to_power,wordValue,tally_length,tally_length,tally_length]

def rowQuotient (p : Prog) := Prog.op .div p (Prog.toPower (Fintype.card G.slots))

def rowDigit (p : Prog) (a : G.slots) :=
  Prog.op .mod (.op .div (.op .mod p (Prog.toPower (Fintype.card G.slots)))
    (Prog.toPower (fintypeEquivFin a).rev.val)) .size

def diagNumber (p : Prog) :=
  Prog.op .cat (Prog.rankOf (k := Fintype.card G.slots) (fun _ => p))
    (.op .times (Prog.toPower (Fintype.card G.slots)) (.lit (fintypeEquivFin G.desc.book.real).val))

theorem diag_number {p : Prog} {x : Fin m} (h : p.eval m d v = tallyBits x.val) :
    (diagNumber G p).eval m d v =
      tallyBits (matrixIndex (rowsRadix G m) x).val := by
  rw [diagNumber,Prog.eval,rank_of _ (fun _ => x) (fun _ => h),Prog.eval,to_power,Prog.eval,
    wordValue,wordValue,tally_length,tally_length,tally_sum]
  rfl

theorem row_digit {p : Prog} {i : Fin (rowTotal G m)} (a : G.slots)
    (h : p.eval m d v = tallyBits i.val) :
    (rowDigit G p a).eval m d v = tallyBits ((rowsRadix G m i).2 a).val := by
  simp only [rowDigit,Prog.eval,h,to_power,wordValue,tally_length]
  rfl

def tagDispatch (p : Prog) (f : G.tags → Prog) :=
  (Prog.onAll (dictionary G.tags) (fun a => (Prog.op .eq (rowQuotient G p)
    (.lit (fintypeEquivFin a).val)).andAlso (f a))).any

theorem tag_dispatch {p : Prog} {i : Fin (rowTotal G m)} (h : p.eval m d v = tallyBits i.val)
    (f : G.tags → Prog) (g : G.tags → Bool) (b : ∀ a, (f a).eval m d v = [g a]) :
    (tagDispatch G p f).eval m d v = [g (rowsRadix G m i).1] := by
  let u := (rowsRadix G m i).1
  let e := (fintypeEquivFin : G.tags ≃ Fin (Fintype.card G.tags))
  have r : (rowQuotient G p).eval m d v = tallyBits (e u).val := by
    rw [rowQuotient,Prog.eval,h,to_power,wordValue,tally_length,tally_length]
    unfold u rowsRadix
    rw [radix_tag]
    simp only [e,Equiv.apply_symm_apply]
    rfl
  rw [tagDispatch,on_exists _ _ (fun a => decide ((e u).val = (e a).val) && g a) (by
    intro a
    rw [Prog.andAlso,Prog.eval,Prog.eval,r,Prog.eval,b,wordValue,tally_length,tally_length]; rfl)]
  apply congrArg (fun z => [z])
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,dictionary_full,true_and,Bool.and_eq_true,decide_eq_true_eq,
    Fin.val_inj,e.injective.eq_iff]
  constructor
  · rintro ⟨_,rfl,z⟩; exact z
  exact fun z => ⟨u,rfl,z⟩

end SparseFO
