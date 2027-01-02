module
public import SparseFO.FiniteNumberings
public import SparseFO.PanelBanks

@[expose] public section
open Function Finset
namespace SparseFO
variable {I : Type} {B : Type*} [Fintype I] (e : BinderOrder I)
    (fork : I → B → B → B) (leaf : (I → Bool) → B)

/-- Walk a numerical ordering, setting the bit of the next variable
in both branches. The final assignment is the dictionary key. -/
def branchBits [DecidableEq I] (fork : I → B → B → B) (leaf : (I → Bool) → B) :
    List I → (I → Bool) → B
  | [],a => leaf a
  | i::l,a => fork i (branchBits fork leaf l (update a i true))
      (branchBits fork leaf l (update a i false))

def bindTable [DecidableEq I] := branchBits fork leaf (consecutive e) (fun _ => false)

open scoped Classical in
omit [Fintype I] in
theorem branch_bits [d : DecidableEq I] (l : List I) (v : I → Bool) :
    branchBits fork leaf l v = expandBits fork leaf l v := by
  have h : d = (fun i j : I => Classical.propDecidable (i=j)) := Subsingleton.elim _ _
  subst d
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => rw [branchBits,expandBits,ih,ih]

theorem bind_read [DecidableEq I] {V : Type*} (run : B → V) (a : I → Bool)
    (step : ∀ i p q, run (fork i p q) = if a i then run p else run q) :
    run (bindTable e fork leaf) = run (leaf a) := by
  rw [bindTable,branch_bits]
  exact expand_read run fork a step leaf _ _ fun i t => (t (consecutive_mem e i)).elim

open scoped Classical in
theorem bind_sum [d : DecidableEq I] (size : B → ℕ)
    (step : ∀ i p q, size (fork i p q) = size p + size q) :
    size (bindTable e fork leaf) = ∑ v, size (leaf v) := by
  have h : d = (fun i j : I => Classical.propDecidable (i=j)) := Subsingleton.elim _ _
  subst d
  rw [bindTable,branch_bits,expand_sum size fork step _ _ _ (consecutive_once e)]
  have t : extensionsAt (consecutive e) (fun _ => false) = univ := by
    ext v
    simp [extensionsAt,consecutive_mem]
  rw [t]

variable {n : ℕ} {P : Type}

/-- Actual addresses use the same bijection as the order of the jobs. -/
def namedBank (src : I → Assembly n P) (q : Assembly n (Fin (Fintype.card I))) : Assembly n P :=
  .bank _ (fun j => src (e.symm j)) q

def namedTap (i : I) (S : Finset (Fin n)) (x : Fin n) : SourcePin n (Fin (Fintype.card I)) :=
  .get (e i) (pinAt S x)

noncomputable def namedRows (v : OpenRows P) (src : I → Assembly n P) : OpenRows (Fin (Fintype.card I)) :=
  fun i => rowRead (onPanel v (src (e.symm i)))

theorem named_bank (v : OpenRows P) (src : I → Assembly n P) (q : Assembly n (Fin (Fintype.card I))) :
    onPanel v (namedBank e src q) = onPanel (namedRows e v src) q := by
  simp only [onPanel,namedBank,loadPanel,panelRun,port_vector]; rfl

theorem named_mass (src : I → Assembly n P) (q : Assembly n (Fin (Fintype.card I))) :
    panelMass (namedBank e src q) = 2 + (∑ i, panelMass (src i)) + panelMass q := by
  rw [namedBank,panelMass]
  congr 2
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

theorem named_read (v : OpenRows P) (src : I → Assembly n P) (i : I)
    (S : Finset (Fin n)) (x : Fin n) :
    portRead (namedRows e v src) (portLink (namedTap e i S x)) =
      rowRead (onPanel v (src i)) (pinOffset (pinAt S x)) := by
  simp only [namedTap,portRead,portLink,namedRows,Equiv.symm_apply_apply]

end SparseFO
