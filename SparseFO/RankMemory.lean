module
public import SparseFO.ReplyMemory
public import SparseFO.TableQuestions

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q k : ℕ} {J : Type}

/-- Global to local indices are constructed once. The spare slot is
independent of the live set and is also used when that set is empty. -/
def vertexMap (S : Finset (Fin n)) :=
  directVector fun x : Fin n => if h : x ∈ S then some ((rankNumbers S).symm ⟨x,h⟩) else none

def liveNames (S : Finset (Fin n)) :=
  directVector fun i => (rankNumbers S i).val

def rankColumn (x₀ : Fin n) (S : Finset (Fin n)) :=
  let idx := vertexMap S
  let names := liveNames S
  fun f : Fin n → Bool =>
    let data := directVector (f ∘ names)
    let spare := f x₀
    fun x => (idx x).elim spare data

theorem rank_column (x₀ : Fin n) (S : Finset (Fin n)) :
    rankColumn x₀ S = storeColumn x₀ S := by
  funext f x
  simp only [rankColumn,vertexMap,liveNames,direct_vector,store_column]
  by_cases m : x ∈ S <;> simp [m]

def rankRows (S : Finset (Fin n)) (near : Fin n → Fin n → Bool) :=
  let idx := vertexMap S
  let names := liveNames S
  let rows := directVector fun i => directVector (near (names i))
  fun x => (idx x).elim (fun _ => false) rows

theorem rank_rows (S : Finset (Fin n)) (near : Fin n → Fin n → Bool) :
    rankRows S near = (writeBall S near).out := by
  funext x y
  simp only [rankRows,vertexMap,liveNames,direct_vector,writeBall,at_family]
  by_cases m : x ∈ S <;> simp [m,at_table]

def pinAddresses (D : BlockData n k) : FrozenRows n Q k J :=
  let drop := directVector D.gone
  let mem := directVector fun x => decide (x ∈ D.cluster)
  let same := directVector fun i => directVector fun x => decide (x = drop i)
  let edge := directVector fun i => directVector fun x => D.edge x (drop i)
  let ball := directVector fun i => directVector fun r : Fin (Span Q+1) =>
    directVector fun x => D.near r x (drop i)
  ⟨drop,fun j => match j with
    | .old _ => fun _ => false
    | .member => mem
    | .same i => same i
    | .neighbor i => edge i
    | .ball i r => ball i r⟩

theorem pin_addresses (D : BlockData n k) (a : MarkInput n J) :
    pinInput (pinAddresses (Q := Q) D) a = frozenBits D a := by
  funext j
  cases j <;> simp only [pinInput,pinAddresses,direct_vector,frozenBits]

end
end SparseFO
