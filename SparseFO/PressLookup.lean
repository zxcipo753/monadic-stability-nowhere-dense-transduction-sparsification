module
public import SparseFO.PressTree

@[expose] public section
open Function Finset
namespace SparseFO


variable {n C a : ℕ} {I : Type}

def keyJob (d : BitStore) (x : Fin n) :=
  (scanPin (oneBinder ()) d x).thenDo fun t => deposit (x,t)

def packRomLine (n : ℕ) (l : List Bool) : RomLine n :=
  if h : l.length = n then ⟨l,h⟩ else ⟨List.replicate n false,by simp⟩

def lineJob (f : Fin n → Fin n → Press n Bool) (x : Fin n) :=
  (spool (fun i => f i x) (List.finRange n)).thenDo fun l => deposit (packRomLine n l)

def pressFetch (d : BitStore) (x : Fin n) (f : Fin n → Fin n → Press n Bool) :
    Press n (Assembly n (Fin (Fintype.card Unit))) :=
  (unpackMask n d).thenDo fun l =>
    (spool (keyJob d) l).thenDo fun keys =>
      (lineJob f x).join (spool (lineJob f) l) (PanelCode.fetch keys)

theorem line_job (f : Fin n → Fin n → Press n Bool) (p : Fin n → Fin n → Bool)
    (h : ∀ i j, (f i j).out = p i j ∧ (f i j).cost ≤ 1) (x : Fin n) :
    (lineJob f x).out = transposeLine p x ∧ (lineJob f x).cost ≤ 2*n+2 := by
  have r := spool_bound (fun i => f i x) (List.finRange n) (fun i => (h i x).2)
  rw [List.length_finRange] at r
  simp only [lineJob,press_result,put_read,spool_result,fun i j => (h i j).1,press_cost,put_cost]
  refine ⟨?_,by omega⟩
  apply Subtype.ext
  rw [packRomLine,dite_eq_left (by simp)]
  simp only [transposeLine,List.ofFn_eq_map]

theorem press_fetch (d : BitStore) (x : Fin n) (f : Fin n → Fin n → Press n Bool)
    (p : Fin n → Fin n → Bool) (h : ∀ i j, (f i j).out = p i j ∧ (f i j).cost ≤ 1)
    (big : 4*n+10 ≤ C) :
    Makes C 0 (pressFetch d x f)
      (gatherPanel x (readSet n d) (readSet n d) (namedTap oneBinder () (readSet n d)) p) := by
  let l := visibleNames (readSet n d)
  have keys (i : Fin n) : (keyJob d i).out = (i,namedTap oneBinder () (readSet n d) i) ∧
      (keyJob d i).cost ≤ 2*n+3 := by
    rw [keyJob,press_result,put_read,(scan_pin _ _ _).1,press_cost,put_cost,(scan_pin _ _ _).2]
    exact ⟨rfl,le_rfl⟩
  have t := line_job f p h
  refine ⟨?_,?_⟩
  · simp only [pressFetch,press_result,press_names,spool_result,join_result,fun i => (keys i).1,
      fun i => (t i).1,gatherPanel,minKeys]
  have k := spool_bound (keyJob d) l (fun i => (keys i).2)
  have u := spool_bound (lineJob f) l (fun i => (t i).2)
  have v := (t x).2
  have bound := Nat.mul_le_mul_right l.length big
  rw [pressFetch,press_cost,press_names,press_cost,join_cost,(unpack_mask n d).2,
    positions,gatherPanel,panelVisits]
  have size : ((l.map (transposeLine p)).map fun _ => (1:ℕ)+0).sum = l.length := by simp [comp_def]
  rw [size]
  have r : C*(1+0+(1+0)+l.length) ≤
      C*(1+((minKeys (namedTap oneBinder () (readSet n d)) l).map fun t =>
        1+pinVisits (fun _ => 0) t.2).sum+(1+0)+l.length) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [zero_add]
  apply le_trans _ r
  unfold l at *
  simp only [add_mul,mul_add,mul_one,mul_zero,mul_assoc] at bound k u ⊢
  omega

def pressLookup (d : BitStore) (x : Fin n) (job : Press n (Assembly n I))
    (f : Fin n → Fin n → Press n Bool) :=
  pressBank oneBinder (fun _ => job) (pressFetch d x f)

theorem press_lookup (d : BitStore) (x : Fin n) (job : Press n (Assembly n I))
    (f : Fin n → Fin n → Press n Bool) (p : Fin n → Fin n → Bool)
    (src : Assembly n I) (v : Makes C a job src)
    (h : ∀ i j, (f i j).out = p i j ∧ (f i j).cost ≤ 1)
    (big : 4*n+10 ≤ C) :
    Makes C a (pressLookup d x job f) (numberedLookup x (readSet n d) src p) := by
  have t := press_bank oneBinder _ _ _ _ (fun _ => a) (fun _ => v)
    (press_fetch d x f p h big) (by omega)
  simpa only [pressLookup,numberedLookup,Fintype.sum_unique,add_zero] using t

end SparseFO
