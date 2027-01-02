module
public import SparseFO.PanelBanks

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO
noncomputable section
variable {n Q k : ℕ} {P I J D R : Type}

def minKeys (t : Fin n → SourcePin n P) (l : List (Fin n)) :=
  l.map (fun x => (x,t x))

def firstRow (v : OpenRows P) (t : Fin n → SourcePin n P) (l : List (Fin n)) :=
  minPort v ((minKeys t l).map namedPort)

theorem first_row_le (v : OpenRows P) (t : Fin n → SourcePin n P) (l : List (Fin n)) (i : ℕ) :
    firstRow v t l ≤ i ↔ n ≤ i ∨
      ∃ x ∈ l, portRead v (portLink (t x)) = true ∧ x.val ≤ i := by
  induction l with
  | nil => simp [firstRow,minKeys,minPort]
  | cons x l ih =>
    change (cond (portRead v (portLink (t x))) (min x.val (firstRow v t l))
      (firstRow v t l)) ≤ i ↔ _
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    cases portRead v (portLink (t x)) <;> simp only [Bool.cond_false,Bool.cond_true,min_le_iff,ih] <;> tauto

def hitNames (v : OpenRows P) (t : Fin n → SourcePin n P) (S : Finset (Fin n)) :=
  S.filter (fun x => portRead v (portLink (t x)) = true)

theorem first_hit (v : OpenRows P) (t : Fin n → SourcePin n P) (S : Finset (Fin n))
    (h : (hitNames v t S).Nonempty) :
    firstRow v t (visibleNames S) = ((hitNames v t S).min' h).val := by
  let a := (hitNames v t S).min' h
  have m : a ∈ hitNames v t S := min'_mem _ h
  obtain ⟨u,e⟩ := mem_filter.mp m
  apply le_antisymm
  · exact (first_row_le v t _ _).mpr (.inr ⟨a,visible_mem.mpr u,e,le_rfl⟩)
  rcases (first_row_le v t (visibleNames S) _).mp le_rfl with j|⟨x,w,z,b⟩
  · exact a.isLt.le.trans j
  exact le_trans (show a.val ≤ x.val from min'_le _ _ (mem_filter.mpr ⟨visible_mem.mp w,z⟩)) b

theorem first_miss (v : OpenRows P) (t : Fin n → SourcePin n P) (S : Finset (Fin n))
    (h : ¬ (hitNames v t S).Nonempty) :
    firstRow v t (visibleNames S) = n := by
  apply le_antisymm ((first_row_le v t _ _).mpr (Or.inl le_rfl))
  rcases (first_row_le v t (visibleNames S) _).mp le_rfl with j|⟨x,w,z,_⟩
  · exact j
  exact (h ⟨x,mem_filter.mpr ⟨visible_mem.mp w,z⟩⟩).elim

def transposeLine (f : Fin n → Fin n → Bool) (x : Fin n) : RomLine n :=
  ⟨List.ofFn fun i => f i x, List.length_ofFn⟩

theorem transpose_read (f : Fin n → Fin n → Bool) (x i : Fin n) :
    rowRead (fillRom (transposeLine f x)) i.val = f i x := by
  simp [rowRead,fillRom,transposeLine,i.isLt]

theorem transpose_miss (f : Fin n → Fin n → Bool) (x : Fin n) :
    rowRead (fillRom (transposeLine f x)) n = false := by
  simp [rowRead,fillRom,transposeLine]

def gatherPanel (x₀ : Fin n) (S A : Finset (Fin n)) (t : Fin n → SourcePin n P)
    (f : Fin n → Fin n → Bool) : Assembly n P :=
  .fetch (minKeys t (visibleNames A)) (transposeLine f x₀) ((visibleNames S).map (transposeLine f))

theorem gather_mass (x₀ : Fin n) (S A : Finset (Fin n)) (t : Fin n → SourcePin n P)
    (f : Fin n → Fin n → Bool) :
    panelMass (gatherPanel x₀ S A t f) = 2+A.card+S.card := by
  simp [gatherPanel,panelMass,minKeys,visible_length]

theorem gather_read (v : OpenRows P) (x₀ : Fin n) (S A : Finset (Fin n))
    (t : Fin n → SourcePin n P) (f : Fin n → Fin n → Bool) :
    onPanel v (gatherPanel x₀ S A t f) =
      rowOf x₀ S (selectColumn A (fun x => portRead v (portLink (t x))) f) := by
  have e (x : Fin n) :
      rowRead (fillRom (transposeLine f x)) (firstRow v t (visibleNames A)) =
        selectColumn A (fun z => portRead v (portLink (t z))) f x := by
    rw [selectColumn]
    split
    next h => rw [first_hit v t A h,transpose_read]; rfl
    next h => rw [first_miss v t A h,transpose_miss]
  unfold firstRow at e
  simp only [onPanel,gatherPanel,loadPanel,panelRun,List.map_map,comp_def,e,rowOf]

theorem gather_any (A : Finset (Fin n)) (a : Fin n → Bool) :
    selectColumn A a (fun _ _ => true) = fun _ => decide (∃ x ∈ A, a x = true) := by
  have e : (A.filter fun x => a x).Nonempty ↔ ∃ x ∈ A, a x = true := by
    simp [Finset.Nonempty]
  funext x
  rw [selectColumn]
  split
  next h => simp [e.mp h]
  next h => simp [mt e.mpr h]

end
end SparseFO
