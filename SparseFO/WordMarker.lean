module
public import SparseFO.WordPage
public import SparseFO.ImagePrice

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]

def zeroTest (r : L 0) := Prog.ask (symbolPos (L := L) ⟨0,r⟩) (k := 0) Fin.elim0

def emptyFlags (D : InputFamily L 0) (r : L 0) :=
  testHead ((zeroTest r).eval 0 (dataFiles D) [])

theorem zero_test (D : InputFamily L 0) (r : L 0) :
    (zeroTest r).eval 0 (dataFiles D) [] = [emptyFlags D r] ∧
      (emptyFlags D r = true ↔ inputFamily D 0 r Fin.elim0) := by
  obtain ⟨b,g,t⟩ := ask_field (v := []) (data_address D ⟨0,r⟩) Fin.elim0 Fin.elim0
    (fun i => i.elim0)
  change (zeroTest r).eval 0 (dataFiles D) [] = [b] at g
  unfold emptyFlags
  rw [g]
  exact ⟨rfl,t⟩

variable [Fintype (L 0)] [Encodable (L 0)]

def markerProg (L : ℕ → Type) [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] :=
  Prog.op .cat (Prog.flag false) (Prog.onAll (dictionary (L 0)) zeroTest)

def withMarker (L : ℕ → Type) [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] (p : Prog) :=
  Prog.branch (.op .eq .size (.lit 0)) (markerProg L) p

theorem marker_image (p : Prog) (D : InputFamily L 0) :
    imageValue 0 (dataFiles D) (withMarker L p).bits =
      false :: (dictionary (L 0)).map (emptyFlags D) := by
  rw [image_value,withMarker,Prog.eval,ite_eq_left (by rfl),markerProg,Prog.eval,
    prog_flag,on_map _ _ _ (fun i => (zero_test D i).1)]; rfl

theorem nonempty_image {m : ℕ} (x : Fin m) (p : Prog) (D : InputFamily L m) :
    imageValue m (dataFiles D) (withMarker L p).bits = p.eval m (dataFiles D) [] := by
  rw [image_value,withMarker,Prog.eval,ite_eq_right]
  have t : m ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt x.isLt)
  simp [testHead,Prog.eval,wordValue,tally_length,t]

end SparseFO
