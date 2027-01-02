module
public import SparseFO.Blowups
public import SparseFO.NowhereStability
public import Mathlib.Data.Fintype.Perm

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO

variable {d : ℕ}

abbrev WordBall (d : ℕ) := {l : List (Fin d) // l.length ≤ d+6}

theorem finite_words (d : ℕ) : Finite (WordBall d) := by
  let f := fun l : WordBall d => fun i : Fin (d+6) => l.val[i.val]?
  apply Finite.of_injective f
  intro a b h
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < d+6
  · exact congrFun h ⟨i,hi⟩
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

attribute [instance] finite_words

def ToggleWord (i : Fin d) : List (Fin d) → List (Fin d)
  | [] => [i]
  | j::l => if i = j then (if l.head? = some i then j::l else l)
            else if (j::l).length < d+6 then i::j::l else j::l

theorem word_size (i : Fin d) (w : WordBall d) :
    (ToggleWord i w.val).length ≤ d+6 := by
  rcases w with ⟨_|⟨j,l⟩,h⟩
  · simp [ToggleWord]
  simp only [ToggleWord]
  split_ifs <;> simp_all only [List.length_cons] <;> omega

theorem toggle_push (i : Fin d) (w : List (Fin d))
    (diff : w.head? ≠ some i) (size : w.length < d+6) : ToggleWord i w = i::w := by
  cases w with
  | nil => rfl
  | cons j l =>
    have ne : i ≠ j := by intro e; exact diff (by rw [e]; rfl)
    simp only [ToggleWord,ne,size,↓reduceIte]

theorem word_involution (i : Fin d) (w : WordBall d) :
    ToggleWord i (ToggleWord i w.val) = w.val := by
  rcases w with ⟨_|⟨j,l⟩,h⟩
  · simp [ToggleWord]
  change ToggleWord i (ToggleWord i (j::l)) = j::l
  by_cases eq : i = j
  · subst j
    by_cases g : l.head? = some i
    · simp [ToggleWord,g]
    have e : ToggleWord i (i::l) = l := by simp [ToggleWord,g]
    rw [e,toggle_push i l g (by simp only [List.length_cons] at h; omega)]
  by_cases a : (j::l).length < d+6
  · have b : (j::l).head? ≠ some i := by simp [Ne.symm eq]
    rw [toggle_push i _ b a]
    simp only [ToggleWord,b,↓reduceIte]
  simp only [ToggleWord,eq,a,↓reduceIte]

def WordLetter (i : Fin d) : Equiv.Perm (WordBall d) where
  toFun w := ⟨_,word_size i w⟩
  invFun w := ⟨_,word_size i w⟩
  left_inv w := Subtype.ext (word_involution i w)
  right_inv w := Subtype.ext (word_involution i w)

abbrev WordPerm (d : ℕ) := Equiv.Perm (WordBall d)
abbrev WordVertex (d : ℕ) := WordPerm d × Bool

def Advance (i : Fin d) (x : WordVertex d) : WordVertex d := (x.1.trans (WordLetter i), !x.2)
def WordEdge (x y : WordVertex d) := ∃ i, Advance i x = y

theorem advance_back (i : Fin d) (x : WordVertex d) : Advance i (Advance i x) = x := by
  apply Prod.ext
  · exact Equiv.ext fun w => Subtype.ext (word_involution i (x.1 w))
  exact Bool.not_not _

theorem advance_inj (x : WordVertex d) : Injective (fun i => Advance i x) := by
  intro i j h
  let empty : WordBall d := ⟨[],by simp⟩
  have t := congrArg (fun z : WordVertex d => (z.1 (x.1.symm empty)).val) h
  change ToggleWord i (x.1 (x.1.symm empty)).val = ToggleWord j (x.1 (x.1.symm empty)).val at t
  simpa [empty,ToggleWord] using t

theorem word_simple (d : ℕ) : Simple (@WordEdge d) := by
  constructor
  · rintro ⟨x,b⟩ ⟨i,e⟩
    have ne : (!b) = b := congrArg Prod.snd e
    cases b <;> contradiction
  rintro x _ ⟨i,rfl⟩
  exact ⟨i,advance_back _ _⟩

end SparseFO
