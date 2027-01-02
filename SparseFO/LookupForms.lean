module
public import SparseFO.FormulaDirectory

@[expose] public section
open Function Finset
namespace SparseFO
abbrev FormEntry := List Bool × List Bool

def loadTrack (p : FormPass) :=
  (launchHead [] (installForm p.1,p.2)).1.out.reverse

def readTrack (s : List Bool) :=
  (parseForms ⟨0,[],[]⟩ s).forms.headD (.eq 0 0)

theorem read_load (p : FormPass) : readTrack (loadTrack p) = (loadOps p).1 := rfl

def seekForm (key : List Bool) : List FormEntry → List Bool × ℕ
  | [] => ([],1)
  | (k,v)::l =>
    let t := sameTrack key k
    if t.1 then (v,t.2+v.length+2)
    else let u := seekForm key l
         (u.1,t.2+v.length+u.2+2)

def seekWork (n : ℕ) : List FormEntry → ℕ
  | [] => 1
  | (_,v)::l => (3*n+2)+v.length+seekWork n l+2

theorem seek_work (key : List Bool) (l : List FormEntry) :
    (seekForm key l).2 ≤ seekWork key.length l := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih =>
    rcases b with ⟨k,v⟩
    have := (same_track key k).2
    simp only [seekForm,seekWork]
    split <;> dsimp only <;> omega

theorem seek_form {I : Type} (k v : I → List Bool) (inj : Injective k)
    {i : I} {l : List I} (mem : i ∈ l) :
    (seekForm (k i) (l.map fun j => (k j,v j))).1 = v i := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [List.map_cons,seekForm]
    have e := (same_track (k i) (k j)).1.trans inj.eq_iff
    split
    next h => rw [e.mp h]
    next h => exact ih ((List.mem_cons.mp mem).resolve_left (mt e.mpr h))

variable {L : ℕ → Type} (G : SchemeData L) [SchemeWiring G] [Encodable (L 0)]
    [Fintype (L 0)] (c : SymbolIndex L)

def formulaDirectory : List FormEntry :=
  (cellDirectory G).map fun z => (cellTrack G z,loadTrack (cellPass G c z))

def fetchFormula (z : OutputCell G) :=
  let t := seekForm (cellTrack G z) (formulaDirectory G c)
  (readTrack t.1,t.2+t.1.length+(cellTrack G z).length)

def fetchAllowance :=
  univ.sup fun z : OutputCell G =>
    seekWork (cellTrack G z).length (formulaDirectory G c) +
      (loadTrack (cellPass G c z)).length + (cellTrack G z).length

theorem fetch_formula (z : OutputCell G) :
    (fetchFormula G c z).1 = installed (cellOps G c z) ∧
    (fetchFormula G c z).2 ≤ fetchAllowance G c := by
  have y := seek_form _ (fun t => loadTrack (cellPass G c t)) (cell_track G) (cell_directory G z)
  change (seekForm (cellTrack G z) (formulaDirectory G c)).1 = _ at y
  dsimp only [fetchFormula]
  rw [y,read_load,(cell_pass G c z).1,(cell_ops G c z).1]
  refine ⟨rfl,?_⟩
  exact (Nat.add_le_add (Nat.add_le_add (seek_work _ _) le_rfl) le_rfl).trans
    (le_sup (f := fun j => seekWork (cellTrack G j).length (formulaDirectory G c) +
      (loadTrack (cellPass G c j)).length + (cellTrack G j).length) (mem_univ z))

end SparseFO
