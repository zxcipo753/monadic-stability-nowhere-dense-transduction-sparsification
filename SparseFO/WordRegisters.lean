module
public import SparseFO.WordMachine

@[expose] public section
open Function Finset
namespace SparseFO
variable {m : ℕ} {d : BitFiles} {v : List ℕ} {α : Type}

def Prog.shift (k : ℕ) : Prog → Prog
  | .arg i => .arg (if i < k then i else i+1)
  | .lit n => .lit n
  | .size => .size
  | .op b p q => .op b (p.shift k) (q.shift k)
  | .branch t p q => .branch (t.shift k) (p.shift k) (q.shift k)
  | .collect p q => .collect (p.shift k) (q.shift (k+1))

theorem shift_index (l v : List ℕ) (z i : ℕ) :
    (l ++ z::v)[if i < l.length then i else i+1]? = (l ++ v)[i]? := by
  split
  next h => rw [List.getElem?_append_left h,List.getElem?_append_left h]
  next h =>
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
      show i+1-l.length = i-l.length+1 by omega,List.getElem?_cons_succ]

theorem shift_read (l v : List ℕ) (z : ℕ) (p : Prog) :
    (p.shift l.length).eval m d (l ++ z::v) = p.eval m d (l ++ v) := by
  induction p generalizing l with
  | lit | size => rfl
  | arg => rw [Prog.shift,Prog.eval,shift_index,Prog.eval]
  | op _ _ _ a b => rw [Prog.shift,Prog.eval,a,b,Prog.eval]
  | branch t p q a b c => rw [Prog.shift,Prog.eval,a l,b l,c l,Prog.eval]
  | collect p q a b =>
    rw [Prog.shift,Prog.eval,Prog.eval,a l]
    congr 1
    funext i
    exact b (i.val::l)

theorem shift_zero (z : ℕ) (p : Prog) :
    (p.shift 0).eval m d (z::v) = p.eval m d v := shift_read [] _ _ _

def Prog.onAll (l : List α) (p : α → Prog) : Prog :=
  l.foldr (fun i r => .op .cat (p i) r) (.lit 0)

theorem on_all (l : List α) (p : α → Prog) :
    (Prog.onAll l p).eval m d v = l.flatMap (fun i => (p i).eval m d v) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [Prog.onAll,List.foldr_cons,Prog.eval,wordValue,List.flatMap_cons,← ih]; rfl

def Prog.any (p : Prog) : Prog := .op .existsBit p (.lit 0)
def Prog.compl (p : Prog) : Prog := .op .neg p (.lit 0)
def Prog.andAlso (p q : Prog) : Prog := .op .both p q
def Prog.flag (b : Bool) : Prog := .op .eq (.lit 1) (.lit b.toNat)

theorem prog_flag (b : Bool) : (Prog.flag b).eval m d v = [b] := by cases b <;> rfl

theorem flat_bits (l : List α) (f : α → Bool) :
    l.flatMap (fun i => [f i]) = l.map f := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,ih,List.singleton_append,List.map_cons]

theorem on_map (l : List α) (p : α → Prog) (f : α → Bool)
    (ok : ∀ x, (p x).eval m d v = [f x]) :
    (Prog.onAll l p).eval m d v = l.map f := by
  rw [on_all]
  simp only [ok,flat_bits]

theorem on_exists (l : List α) (p : α → Prog) (f : α → Bool)
    (ok : ∀ x, (p x).eval m d v = [f x]) :
    ((Prog.onAll l p).any).eval m d v = [l.any f] := by
  simp only [Prog.any,Prog.eval,on_map l p f ok,wordValue,List.any_map,id_comp]

theorem collect_words (p q : Prog) {n : ℕ} (h : (p.eval m d v).length = n)
    (b : Fin n → List Bool) (e : ∀ i, q.eval m d (i.val::v) = b i) :
    (Prog.collect p q).eval m d v = (List.finRange n).flatMap b := by
  subst n
  rw [Prog.eval,show (fun i : Fin (p.eval m d v).length => q.eval m d (i.val::v)) = b from funext e]

theorem collect_flags (p q : Prog) {n : ℕ} (h : (p.eval m d v).length = n)
    (b : Fin n → Bool) (e : ∀ i, q.eval m d (i.val::v) = [b i]) :
    (Prog.collect p q).eval m d v = (List.finRange n).map b := by
  rw [collect_words p q h (fun i => [b i]) e,flat_bits]

theorem collect_any (p q : Prog) {n : ℕ} (h : (p.eval m d v).length = n)
    (b : Fin n → Bool) (e : ∀ i, q.eval m d (i.val::v) = [b i]) :
    (Prog.collect p q).any.eval m d v = [(List.finRange n).any b] := by
  rw [Prog.any,Prog.eval,collect_flags p q h b e,wordValue,List.any_map,id_comp]

def Prog.toPower : ℕ → Prog
  | 0 => .lit 1
  | k+1 => .op .times (Prog.toPower k) .size

theorem to_power (k : ℕ) : (Prog.toPower k).eval m d v = tallyBits (m^k) := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    rw [Prog.toPower,Prog.eval,ih,Prog.eval,wordValue,pow_succ]
    simp [tallyBits]

theorem read_arg (i x : ℕ) (h : v[i]? = some x) :
    (Prog.arg i).eval m d v = tallyBits x := by rw [Prog.eval,h]; rfl

end SparseFO
