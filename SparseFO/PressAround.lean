module
public import SparseFO.PressLookup
public import SparseFO.PhysicalSites

@[expose] public section
open Function Finset
namespace SparseFO


variable {n C a : ℕ} {I : Type}

def pressAround (g d : BitStore) (x : Fin n) (b z : ℕ) (job : Press n (Assembly n I)) :=
  (scanLive n d).thenDo fun live =>
    if live then
      (readOp (.site g d (siteCode b))).thenDo fun t =>
        pressLookup d x job fun i j => readOp (.near t z i j)
    else pressLookup d x job fun _ _ => deposit false

theorem lookup_room (d : BitStore) (x : Fin n) (job : Press n (Assembly n I))
    (f : Fin n → Fin n → Press n Bool) (p : Fin n → Fin n → Bool)
    (src : Assembly n I) (v : Makes C a job src)
    (h : ∀ i j, (f i j).out = p i j ∧ (f i j).cost ≤ 1)
    (big : 4*n+10 ≤ C) :
    let y := numberedLookup x (readSet n d) src p
    (pressLookup d x job f).out = y ∧ (pressLookup d x job f).cost+(2*n+2) ≤ a+C*positions y := by
  obtain ⟨u,t⟩ := bank_account oneBinder _ _ _ _ (fun _ => a) (fun _ => v)
    (press_fetch d x f p h big) (by omega)
  rw [Fintype.sum_unique,add_zero] at t
  exact ⟨u,(Nat.add_le_add_left (show 2*n+2 ≤ C-2 by omega) _).trans
    ((Nat.le_add_right _ _).trans t)⟩

theorem press_around (g d : BitStore) (x : Fin n) (b z : ℕ)
    (job : Press n (Assembly n I)) (src : Assembly n I)
    (v : Makes C a job src) (big : 4*n+10 ≤ C) :
    Makes C (8*liveSiteReads n g d b+a) (pressAround g d x b z job)
      (numberedLookup x (readSet n d) src (rawBall n g d b z)) := by
  simp only [Makes,pressAround,press_result,press_cost,(scan_live n d).1,(scan_live n d).2,
    liveSiteReads,rawBall]
  split
  · simp only [press_result,press_cost,op_read,op_cost,PressOp.price,PressOp.read]
    obtain ⟨u,t⟩ := lookup_room d x job
      (fun i j => readOp (.near ((siteCode b).eval n g d) z i j))
      (((siteCode b).eval n g d).bit z) src v (fun i j => ⟨rfl,le_rfl⟩) big
    exact ⟨u,by omega⟩
  obtain ⟨u,t⟩ := lookup_room d x job (fun _ _ => deposit false)
    (fun _ _ => false) src v (fun _ _ => ⟨rfl,le_rfl⟩) big
  exact ⟨u,by rw [mul_zero,zero_add,add_comm]; exact t⟩

theorem positions_pos (p : Assembly n I) : 0 < positions p := by
  cases p <;> rw [positions,panelVisits] <;> omega

theorem empty_combine (x : Fin n) (d : BitStore) (big : 4*n+10 ≤ C) :
    let job := pressCombine (I := I) emptyBinder x d Empty.elim (fun _ => false)
    let y := numberedCombine (P := I) emptyBinder x (readSet n d) Empty.elim (fun _ => false)
    job.out = y ∧ job.cost+(2*n+2) ≤ C*positions y := by
  intro job y
  have h : Makes (2*n+4) 0 job y := by
    have t := press_combine (I := I) emptyBinder x d Empty.elim (fun _ => false)
      Empty.elim (fun _ => 0) (fun i => i.elim) le_rfl
    rw [sum_const_zero] at t
    exact t
  refine ⟨h.1,?_⟩
  have u := Nat.mul_le_mul_right (positions y) (show 2*n+4+(2*n+2) ≤ C by omega)
  rw [add_mul] at u
  have := Nat.le_mul_of_pos_right (2*n+2) (positions_pos y)
  have := h.2
  omega

end SparseFO
