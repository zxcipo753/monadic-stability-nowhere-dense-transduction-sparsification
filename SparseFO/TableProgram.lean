module
public import SparseFO.TableWrites

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q k : ℕ} {P I R J : Type}

abbrev Runner (n : ℕ) (P : Type) := MarkInput n P → Fin n → Bool

/-- Pay one handle per vector of alternatives as well as building
each alternative. The vector is allocated before the marks arrive. -/
def writeChoices {B : Type} [Fintype I] (f : I → Built B) : Built (I → B) :=
  let v := writeFamily f
  ⟨v.out,1+v.writes⟩

theorem at_choice {B : Type} [Fintype I] (f : I → Built B) (i : I) :
    (writeChoices f).out i = (f i).out := at_family _ _

def writeSwitch [Fintype I] (route : Fin n → I) (which : Fin n → Option (Fin k)) :
    Built ((I → Option (Fin k) → Fin n → Bool) → Fin n → Bool) :=
  let u := writeTable route
  let v := writeTable which
  ⟨fun f x => f (u.out x) (v.out x) x, u.writes+v.writes⟩

theorem switch_read [Fintype I] (route : Fin n → I) (which : Fin n → Option (Fin k))
    (f : I → Option (Fin k) → Fin n → Bool) :
    (writeSwitch route which).out f = fun x => f (route x) (which x) x := by
  funext x; simp only [writeSwitch,at_table]

/-- The output of the builder still accepts arbitrary input marks.
Its captured tables include the local and global addresses, all truth
tables, all possible replies and the complete rows of the ball tests. -/
def prepareRows (x₀ : Fin n) : {P : Type} → MarkProgram n Q P → Finset (Fin n) → Built (Runner n P)
  | _,.read j,S => let w := writeSlots x₀ S
                   ⟨fun a => w.out (a j),w.writes⟩
  | _,@MarkProgram.combine _ _ _ _ _ p f,S =>
    let w := writeSlots x₀ S
    let t := writeTable f
    let b := writeFamily fun i => prepareRows x₀ (p i) S
    ⟨fun a =>
      let u := storedArray fun i => b.out i a
      w.out (fun x => t.out (fun i => u i x)),w.writes+t.writes+b.writes⟩
  | _,.any A p,S =>
    let w := writeSlots x₀ S
    let b := prepareRows x₀ p A
    ⟨fun a =>
      let u := b.out a
      let truth := decide (∃ x ∈ A, u x = true)
      w.out (fun _ => truth),w.writes+b.writes⟩
  | _,.around A near p,S =>
    let w := writeSlots x₀ S
    let b := prepareRows x₀ p A
    let d := writeBall A near
    ⟨fun a => w.out (selectColumn A (b.out a) d.out),w.writes+d.writes+b.writes⟩
  | _,@MarkProgram.split _ _ _ J _ _ _ _ D route which p sub,S =>
    let w := writeSlots x₀ S
    let m := writeSwitch route which
    let b := writeFamily fun j => prepareRows x₀ (p j) S
    let loc := writeFamily fun i => writePins (J := J) (Q := Q) (D i)
    let bank := writeFamily fun i => writeChoices fun z => writeChoices fun r =>
      prepareRows x₀ (sub i z r) (D i).child
    ⟨fun a =>
      let u := storedArray fun j => b.out j a
      let cells := storedArray fun i =>
        let input := pinInput (loc.out i) u
        let r := storedArray fun j => storedArray fun z => input j ((loc.out i).gone z)
        storedArray fun z => bank.out i z r input
      w.out (m.out cells),b.writes + (w.writes+m.writes) + (loc.writes+bank.writes)⟩

end
end SparseFO
