module
public import SparseFO.WordRows

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (G : SchemeData L) [SchemeWiring G] (c : SymbolIndex L) {m : ℕ} {v : List ℕ}
    (x : Fin m) (D : InputFamily L m)

def cellRegs (p q : Prog) (j : ℕ) : Prog :=
  let l := generatedLayout G
  if t : j < l.count then Sum.elim (rowDigit G p) (rowDigit G q) (l.pos.symm ⟨j,t⟩)
  else .lit 0

def cellProg (z : Cell G.tags G.marks G.labels (L 0)) (p q : Prog) :=
  formulaProg c (.lit 0) (generatedCells c G (generatedLayout G) z) (cellRegs G p q)

variable {p q : Prog} {i j : Fin (rowTotal G m)}

theorem cell_regs (e : x.val = 0)
    (a : p.eval m (dataFiles D) v = tallyBits i.val)
    (b : q.eval m (dataFiles D) v = tallyBits j.val) :
    regMatch D x (cellRegs G p q) v (Arguments (generatedLayout G)
      (rowsRadix G m i).2 (rowsRadix G m j).2) := by
  intro k
  unfold cellRegs
  dsimp only
  split
  next t =>
    rw [Lookup,Arguments,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact t),
      List.getElem_ofFn,Option.getD_some,comp_apply]
    cases (generatedLayout G).pos.symm ⟨k,t⟩ with
    | inl r => exact row_digit G r a
    | inr r => exact row_digit G r b
  next t =>
    rw [Lookup,Arguments,List.getElem?_eq_none (by rw [List.length_ofFn]; omega),
      Option.getD_none,e,Prog.eval]

theorem cell_prog (e : x.val = 0)
    (a : p.eval m (dataFiles D) v = tallyBits i.val)
    (b : q.eval m (dataFiles D) v = tallyBits j.val) (z : Cell G.tags G.marks G.labels (L 0)) :
    (cellProg G c z p q).eval m (dataFiles D) v =
      [rowArray G c (loadInput c x (sendInput D)) x z i j] := by
  unfold cellProg rowArray
  rw [tape_matrix,← e,formula_prog D x c _ (cell_regs G x D e a b)]
  rfl

def pairProg (p q : Prog) (f : G.tags → G.tags → Cell G.tags G.marks G.labels (L 0)) :=
  tagDispatch G p fun u => tagDispatch G q fun w => cellProg G c (f u w) p q

theorem pair_prog (e : x.val = 0) (a : p.eval m (dataFiles D) v = tallyBits i.val)
    (b : q.eval m (dataFiles D) v = tallyBits j.val)
    (f : G.tags → G.tags → Cell G.tags G.marks G.labels (L 0)) :
    (pairProg G c p q f).eval m (dataFiles D) v =
      [rowArray G c (loadInput c x (sendInput D)) x
        (f (rowsRadix G m i).1 (rowsRadix G m j).1) i j] := by
  let val := fun u w => rowArray G c (loadInput c x (sendInput D)) x (f u w) i j
  exact tag_dispatch G a _ (fun u => val u (rowsRadix G m j).1) fun u =>
    tag_dispatch G b _ (val u) fun w => cell_prog G c x D e a b _

def keepProg (p : Prog) :=
  (tagDispatch G p fun u => cellProg G c (.live u) p p).andAlso
    (Prog.collect (countRows G) ((Prog.op .lt (.arg 0) (p.shift 0)).andAlso
      (pairProg G c (.arg 0) (p.shift 0) Cell.same))).any.compl

theorem keep_prog (e : x.val = 0) (a : p.eval m (dataFiles D) v = tallyBits i.val) :
    (keepProg G c p).eval m (dataFiles D) v =
      [FirstRow (rowTests G c (loadInput c x (sendInput D)) x) i] := by
  let r := rowArray G c (loadInput c x (sendInput D)) x
  let t := rowTests G c (loadInput c x (sendInput D)) x
  let f := fun j => decide (j < i) && t.same j i
  have h (j : Fin (rowTotal G m)) :
      ((Prog.op .lt (.arg 0) (p.shift 0)).andAlso
        (pairProg G c (.arg 0) (p.shift 0) Cell.same)).eval m (dataFiles D) (j.val::v) = [f j] := by
    have u : (Prog.arg 0).eval m (dataFiles D) (j.val::v) = tallyBits j.val := rfl
    have b := (shift_zero (m := m) (d := dataFiles D) (v := v) j.val p).trans a
    rw [Prog.andAlso,Prog.eval,pair_prog G c x D e u b,Prog.eval,u,b,wordValue,wordValue,
      tally_length,tally_length]; rfl
  rw [keepProg,Prog.andAlso,Prog.eval,tag_dispatch G a _ (fun u => r (.live u) i i)
    (fun _ => cell_prog G c x D e a a _),Prog.compl,Prog.eval,
    collect_any _ _ (count_rows G) f h,wordValue,wordValue]
  change [t.live i && !(List.any _ f)] = [FirstRow t i]
  apply congrArg (fun z => [z])
  apply Bool.eq_iff_iff.mpr
  simp [first_row,f,← Bool.not_eq_true]

end SparseFO
