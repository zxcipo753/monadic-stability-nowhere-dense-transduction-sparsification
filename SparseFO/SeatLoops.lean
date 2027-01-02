module
public import SparseFO.WordPorts

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G] {m : ℕ}
    {d : BitFiles} {v : List ℕ}

def allSeats (G : SchemeData L) [SchemeWiring G] (m : ℕ) :=
  allVertices G.labels (List.finRange (rowTotal G m))

def seatLoop (f : SeatExpr G → Prog) :=
  Prog.op .cat (f .marker)
    (.collect (countRows G) (Prog.onAll (allPorts G.labels (Prog.arg 0)) f))

theorem ports_loop (f : SeatExpr G → Prog) (b : Seat G m → List Bool)
    (h : ∀ p i, SeatEval G d v p i → (f p).eval m d v = b i)
    {p : Prog} {i : RowId G m} (a : p.eval m d v = tallyBits i.val) :
    (Prog.onAll (allPorts G.labels p) f).eval m d v = (allPorts G.labels i).flatMap b := by
  rw [on_all]
  have r (l : List G.labels) : ((l.map fun z => Vertex.right z p).flatMap fun j =>
      (f j).eval m d v) = (l.map fun z => Vertex.right z i).flatMap b := by
    simp only [List.flatMap_map,h _ _ (.right _ a)]
  have t (l : List G.labels) : ((l.map fun z => Vertex.left z p).flatMap fun j =>
      (f j).eval m d v) = (l.map fun z => Vertex.left z i).flatMap b := by
    simp only [List.flatMap_map,h _ _ (.left _ a)]
  let l := dictionary G.labels
  unfold allPorts
  simp only [List.flatMap_append,List.flatMap_cons,h _ _ (.base a)]
  have u := t l
  have w := r l
  simp only [l,dictionary,List.map_ofFn,comp_def] at u w
  rw [u,w]

theorem seat_loop (f : SeatExpr G → Prog) (b : Seat G m → List Bool)
    (h : ∀ p i, SeatEval G d v p i → (f p).eval m d v = b i)
    (step : ∀ n p i, SeatEval G d (n::v) p i → (f p).eval m d (n::v) = b i) :
    (seatLoop G f).eval m d v = (allSeats G m).flatMap b := by
  rw [seatLoop,Prog.eval,wordValue,h _ _ .marker,collect_words _ _ (count_rows G)
      (fun i => (allPorts G.labels i).flatMap b) (fun i => ports_loop G f b (step i.val) rfl)]
  simp only [allSeats,allVertices,List.flatMap_cons,List.flatMap_assoc]

theorem seat_loop_map (f : SeatExpr G → Prog) (b : Seat G m → Bool)
    (h : ∀ v p i, SeatEval G d v p i → (f p).eval m d v = [b i]) :
    (seatLoop G f).eval m d v = (allSeats G m).map b := by
  rw [seat_loop G f (fun i => [b i]) (h v) (fun n => h (n::v)),flat_bits]

variable [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]

/-- An inner column loop must shift the outer row register once,
except for the isolated marker, which has no row register. -/
def linkLoop (c : SymbolIndex L) (p : SeatExpr G) :=
  Prog.op .cat (linkProg G c p .marker)
    (.collect (countRows G) (Prog.onAll (allPorts G.labels (Prog.arg 0))
      (linkProg G c (shiftSeat G p))))

variable (c : SymbolIndex L) (x : Fin m) (D : InputFamily L m)

theorem link_loop (e : x.val = 0) {p : SeatExpr G} {i : Seat G m}
    (a : SeatEval G (dataFiles D) v p i) :
    (linkLoop G c p).eval m (dataFiles D) v =
      (allSeats G m).map (fun j => RunBits (bitInput D) (linkGate G c x i j)) := by
  let b := fun j => [RunBits (bitInput D) (linkGate G c x i j)]
  have u (j : RowId G m) := ports_loop G (linkProg G c (shiftSeat G p)) b
    (fun _ _ g => link_prog G c x D e (shift_seat G a j.val) g) (i := j) (p := .arg 0) rfl
  rw [linkLoop,Prog.eval,wordValue,link_prog G c x D e a .marker,
    collect_words _ _ (count_rows G) _ u,← flat_bits]
  simp only [allSeats,allVertices,List.flatMap_cons,List.flatMap_assoc,b]

end SparseFO
