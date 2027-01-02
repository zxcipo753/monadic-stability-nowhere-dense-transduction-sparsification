module
public import SparseFO.WordArithmetic
public import SparseFO.ZLoadCost

@[expose] public section
open Function Finset
namespace SparseFO
open Encodable
variable {L : ℕ → Type} {m k w : ℕ} {d : BitFiles} {v : List ℕ}

def bitFieldData : RelationData m k → List Bool × List (List Bool)
  | .dense f => (List.ofFn f,[])
  | .listed l _ => ([],l.map tupleWord)

def Prog.ask (i : ℕ) (r : Fin k → Prog) :=
  (Prog.op .cat (.op .dense (.lit i) (Prog.rankOf r))
    (.op .listed (.lit i) (Prog.printTuple r))).any

theorem ask_field {i : ℕ} {D : RelationData m k} (hd : d[i]? = some (bitFieldData D))
    (r : Fin k → Prog) (x : Fin k → Fin m) (h : ∀ j, (r j).eval m d v = tallyBits (x j).val) :
    ∃ b : Bool, (Prog.ask i r).eval m d v = [b] ∧ (b = true ↔ relationTruth D x) := by
  have a : (Prog.rankOf r).eval m d v = tallyBits (lexSlots m k x).val := rank_of r x h
  simp only [Prog.ask,Prog.any,Prog.eval,a,print_tuple r x h,wordValue,tally_length,hd,Option.getD_some]
  cases D with
  | dense f => exact ⟨f (lexSlots m k x),by
      simp [bitFieldData,(lexSlots m k x).isLt],Iff.rfl⟩
  | listed l hl =>
    refine ⟨(l.map tupleWord).contains (tupleWord x),?_,?_⟩
    · simp [bitFieldData]
    simp [relationTruth,List.mem_map,tuple_word_inj.eq_iff]

theorem tuple_space (x : Fin k → Fin m) : (tupleWord x).length ≤ k*(m+1) := by
  rw [tupleWord,List.length_flatMap]
  apply (list_ceiling _ _ (m+1) fun j => ?_).trans (by rw [List.length_finRange])
  simp only [fieldWord,List.length_append,tally_length,List.length_singleton]
  exact Nat.succ_le_succ (x j).isLt.le

theorem field_space (D : RelationData m k) :
    fileCells (bitFieldData D) ≤ m^k*(k*(m+1)+1)+2 := by
  cases D with
  | dense f =>
    simp only [bitFieldData,fileCells,List.length_ofFn,List.map_nil,List.sum_nil,add_zero]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
  | listed l hl =>
    have t := hl.length_le_card
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at t
    simp only [bitFieldData,fileCells,List.length_nil,zero_add,List.map_map]
    exact Nat.add_le_add_right ((list_ceiling _ _ _ fun i =>
      Nat.succ_le_succ (tuple_space i)).trans (Nat.mul_le_mul_right _ t)) _

variable [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]

def dataFiles (D : InputFamily L m) : BitFiles :=
  (letters L).map fun s => bitFieldData (D s)

def symbolPos (s : SymbolSet L) := (fintypeEquivFin s).val

theorem data_address (D : InputFamily L m) (s : SymbolSet L) :
    (dataFiles D)[symbolPos s]? = some (bitFieldData (D s)) := by
  rw [dataFiles,List.getElem?_map,letters,symbolPos,List.getElem?_eq_getElem (by
    rw [List.length_ofFn]; exact (fintypeEquivFin s).isLt),List.getElem_ofFn]
  simp

def dataBudget (L : ℕ → Type) [Fintype (SymbolSet L)] (w : ℕ) :=
  let q := (LoopBound.fixed (w+1)).times linearSlot
  let r := ((LoopBound.mk 1 (w+1)).times (q.plus (.fixed 1))).plus (.fixed 2)
  ((LoopBound.fixed (Fintype.card (SymbolSet L))).times r).plus (.fixed 1)

theorem data_space (a : Fits L w) (D : InputFamily L m) :
    inputCells (dataFiles D) ≤ (dataBudget L w).atSize m := by
  simp only [inputCells,dataFiles,List.map_map]
  apply loops_plus _ (loops_fixed 1 m)
  refine (list_ceiling _ _ _ fun s => ?_).trans (loops_times
    (by rw [letters,List.length_ofFn]; exact loops_fixed _ _) (le_refl _))
  have t : s.1 ≤ w+1 := by
    rcases s with ⟨_|n,r⟩
    · exact Nat.zero_le _
    exact Nat.succ_le_succ (a n r)
  refine (field_space (D s)).trans (loops_plus (loops_times ?_
    (loops_plus (loops_times (t.trans (loops_fixed _ _)) (linear_slot _)) (loops_fixed 1 _)))
      (loops_fixed 2 _))
  simp only [LoopBound.atSize,one_mul]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) t)

end SparseFO
