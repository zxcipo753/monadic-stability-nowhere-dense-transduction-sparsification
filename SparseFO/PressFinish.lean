module
public import SparseFO.PressExecution
public import SparseFO.PressDepth
public import SparseFO.IndexedTime

@[expose] public section
open Function Finset
namespace SparseFO


variable {n C a k m : ℕ} {P : Type}

def endRow (x : Fin n) (d : BitStore) : Press n (Assembly n (Fin (Fintype.card Unit))) :=
  let f := fun y => pressWire (scanPin (oneBinder ()) d y)
  (f x).join (spool f (List.finRange n)) PanelCode.put

theorem end_row (x : Fin n) (d : BitStore) (u : readSet n d = univ) (big : 4*n+10 ≤ C) :
    let f := fun i => CellMux.wire (namedTap oneBinder () (univ : Finset (Fin n)) i)
    Makes C 0 (endRow x d) (.put (f x) ((List.finRange n).map f)) := by
  intro f
  have h := press_slots x d _ _ (C := C) (fun y => press_wire (scanPin (oneBinder ()) d y)
    (namedTap oneBinder () (readSet n d) y) ⟨(scan_pin _ _ _).1,
      (scan_pin _ _ _).2.le.trans (by omega)⟩ (by omega)) (by omega)
  have z : visibleNames (univ : Finset (Fin n)) = List.finRange n := by simp [visibleNames]
  rw [putSlots,u] at h
  simp only [endRow,pressSlots,Makes,press_result,press_cost,press_names,u,z,(unpack_mask n d).2] at h ⊢
  exact ⟨h.1,(Nat.le_add_left _ _).trans h.2⟩

def wrapTape (x : Fin n) (d : BitStore) (job : Press n (Assembly n P)) :=
  pressBank oneBinder (fun _ => job) (endRow x d)

theorem wrap_tape (x : Fin n) (d : BitStore) (job : Press n (Assembly n P)) (p : Assembly n P)
    (u : readSet n d = univ) (h : Makes C a job p) (big : 4*n+10 ≤ C) :
    Makes C a (wrapTape x d job) (numericFinish x p) := by
  have z := press_bank oneBinder _ _ _ _ (fun _ => a) (fun _ => h)
    (end_row x d u big) (by omega)
  rw [Fintype.sum_unique,add_zero] at z
  exact z

def paperJob (n : ℕ) (g : BitStore) (p : GraphQuestion P k) (h : ℕ)
    (c : BinderFiles ((emitQuestion p).2 h)) : Press n (Assembly n P) :=
  if t : 0 < n then
    let x : Fin n := ⟨0,t⟩
    (fullRow n).thenDo fun d =>
      wrapTape x d (weave g (fieldSize p h) x ((emitQuestion p).2 h)
        c Fin.elim0 d (coldPins n P))
  else deposit (.put (.wire (.fixed (emptyQuestion p))) [])

def directoryRate (p : GraphQuestion P k) (h : ℕ) := 2*countRecipe ((emitQuestion p).2 h)+20

theorem directory_rate (n : ℕ) (p : GraphQuestion P k) (h : ℕ) :
    8*n+2*countRecipe ((emitQuestion p).2 h)+10 ≤ (directoryRate p h+1)*(n+1) := by
  rw [directoryRate,add_mul,add_mul,mul_add,mul_one]
  omega

theorem paper_job {g : BitStore} {E : Fin n → Fin n → Prop} (e : ShowsGraph g E)
    (p : GraphQuestion P k) (c : CodeOrders n g p) :
    let job := paperJob n g p (readDepth n g p) c
    job.out = indexedPanel n g p c ∧
    job.cost ≤ 8*(allDispatch n g p+siteTraffic n g p)+buildTraffic (directoryRate p) n g p c := by
  let h := readDepth n g p
  let r := (emitQuestion p).2 h
  let d := bitRow (fun _ : Fin n => true)
  let C := (directoryRate p h + 1)*(n+1)
  have big : 8*n+2*countRecipe r+10 ≤ C := directory_rate n p h
  have traffic : buildTraffic (directoryRate p) n g p c = C*(positions (indexedPanel n g p c)+1) :=
    (mul_assoc _ _ _).symm
  intro job
  rw [traffic]
  unfold job paperJob indexedPanel buildPanel allDispatch siteTraffic
  split
  next t =>
    let x := (⟨0,t⟩ : Fin n)
    have all : readSet n d = univ := by
      have z : d = maskWord univ := bit_row (by simp)
      rw [z,read_set]
    have w := press_execution (C := C) e (fieldSize p h) x r c Fin.elim0 d (coldPins n P)
      (externalPins n P) (fun i => i.elim0) (packed_row _) (cold_pins (by omega)) big
    obtain ⟨res,price⟩ := wrap_tape x d _ _ all w (by omega)
    rw [press_result,press_cost,(full_row n).1,mul_add C,mul_one]
    refine ⟨res,?_⟩
    have l : (fullRow n).cost ≤ C := (full_row n).2.trans (by omega)
    exact (Nat.add_le_add l price).trans (by
      rw [scanCharge,add_comm C,add_assoc])
  exact ⟨rfl,by rw [put_cost,mul_add C,mul_one]; omega⟩

end SparseFO
