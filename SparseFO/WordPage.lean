module
public import SparseFO.SeatLoops
public import SparseFO.BitSearchRun

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    (G : SchemeData L) [SchemeWiring G] (c : SymbolIndex L) {m : ℕ} {v : List ℕ}
    (x : Fin m) (D : InputFamily L m)

def originLoop (G : SchemeData L) [SchemeWiring G] :=
  Prog.op .cat (Prog.flag false)
    (.collect (countRows G) (Prog.onAll (allPorts G.labels (Prog.arg 0))
      (originProg G (.arg 1))))

theorem origin_loop (y : Fin m) :
    (originLoop G).eval m (dataFiles D) (y.val::v) =
      (allSeats G m).map (fun j => RunBits (bitInput D) (originGate G y j)) := by
  let b := fun j => [RunBits (bitInput D) (originGate G y j)]
  have u (j : RowId G m) := ports_loop G (originProg G (.arg 1)) b
    (fun _ _ g => origin_prog G D (r := .arg 1) (y := y) (v := j.val::y.val::v) rfl g)
    (i := j) (p := .arg 0) rfl
  rw [originLoop,Prog.eval,wordValue,prog_flag,
    collect_words _ _ (count_rows G) _ u,← flat_bits]
  simp only [allSeats,allVertices,List.flatMap_cons,List.flatMap_assoc,b]
  rfl

variable [Fintype (L 0)] [Encodable (L 0)]

def pageProg (k : ℕ) :=
  Prog.op .cat (.op .cat (.op .cat (.op .cat
    (.op .cat (.lit (k+1)) (Prog.flag false)) (seatLoop G (seatProg G c)))
    (Prog.onAll (labelList G) fun u => seatLoop G (colorProg G c u)))
    (seatLoop G (linkLoop G c))) (.collect .size (originLoop G))

def portAnswer (i : PortBit G m) := RunBits (bitInput D) (portGate G c x i)

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem seat_stream (e : x.val = 0) :
    (seatLoop G (seatProg G c)).eval m (dataFiles D) v =
      (allSeats G m).map (fun i => portAnswer G c x D (.present i)) :=
  seat_loop_map G _ _ (fun _ _ _ h => seat_prog G c x D e h)

theorem color_stream (e : x.val = 0) :
    (Prog.onAll (labelList G) (fun u => seatLoop G (colorProg G c u))).eval m (dataFiles D) v =
      (labelList G).flatMap fun u => (allSeats G m).map fun i => portAnswer G c x D (.color u i) := by
  rw [on_all]
  apply congrArg (fun f => (labelList G).flatMap f)
  funext u
  exact seat_loop_map G _ _ (fun _ _ _ h => color_prog G c x D e h u)

omit [Fintype (L 0)] [Encodable (L 0)] in
theorem link_stream (e : x.val = 0) :
    (seatLoop G (linkLoop G c)).eval m (dataFiles D) v =
      (allSeats G m).flatMap fun i => (allSeats G m).map fun j => portAnswer G c x D (.link i j) :=
  seat_loop G _ _ (fun _ _ a => link_loop G c x D e a) (fun _ _ _ a => link_loop G c x D e a)

theorem page_prog (e : x.val = 0) (k : ℕ) :
    (pageProg G c k).eval m (dataFiles D) v = (portOrder G m k).map (portAnswer G c x D) := by
  have y : (Prog.collect .size (originLoop G)).eval m (dataFiles D) v =
      (List.finRange m).flatMap (fun y => (allSeats G m).map fun j => portAnswer G c x D (.origin y j)) :=
    collect_words (m := m) (v := v) (d := dataFiles D) .size (originLoop G) (tally_length m) _ (fun i => origin_loop G D i)
  rw [pageProg,Prog.eval,Prog.eval,Prog.eval,Prog.eval,Prog.eval,
    Prog.eval,prog_flag,seat_stream G c x D e,color_stream G c x D e,link_stream G c x D e,y]
  simp only [wordValue,portOrder,List.map_append,List.map_replicate,List.map_cons,List.map_nil,
    List.map_map,List.map_flatMap,comp_def,allSeats,tallyBits]
  rfl

theorem page_report (e : x.val = 0) (k : ℕ) :
    PortReport G c x D k (imageValue m (dataFiles D) (pageProg G c k).bits).reverse := by
  rw [image_value,page_prog G c x D e]
  exact ⟨_,rfl,port_order G k,fun z => (bit_literal _ _).1,seat_gate G c x D,
    color_gate G c x D,link_gate G c x D,origin_gate G c x D⟩

end SparseFO
