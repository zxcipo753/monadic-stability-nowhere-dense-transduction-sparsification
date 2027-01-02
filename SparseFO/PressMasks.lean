module
public import SparseFO.PressPaths

@[expose] public section
open Function Finset
namespace SparseFO


variable {n l : ℕ}

def nearJob (a : SiteData n) (r : ℕ) (v : List (Fin n)) (x : Fin n) :=
  pollList (fun i => readOp (.near a r i x)) v

theorem near_job (a : SiteData n) (r : ℕ) (v : List (Fin n)) (x : Fin n) :
    (nearJob a r v x).out = clusterBit a r v x ∧ (nearJob a r v x).cost = 2*v.length+1 := by
  simp only [nearJob,(poll_list _ _).1,(poll_list _ _).2,op_read,op_cost,PressOp.read,PressOp.price]
  simp [clusterBit,mul_comm]

def cutJob (F : TrailStack n l) (r : ℕ) (v : List (Fin n)) (x : Fin n) : Press n Bool :=
  match v.head? with
  | none => deposit false
  | some y => (deposit (x == y)).join
      (pollList (fun i => probePath (F i) r y x) (List.finRange l)) (· || ·)

theorem cut_job (F : TrailStack n l) (r : ℕ) (v : List (Fin n)) (x : Fin n)
    (h : ShortStack F r) :
    (cutJob F r v x).out = cutBit F r v x ∧ (cutJob F r v x).cost ≤ (2*(3*r+1)+3)*l+3 := by
  rw [cutJob,cutBit]
  cases v.head? with
  | none => exact ⟨rfl,by simp only [put_cost]; omega⟩
  | some y =>
    simp only [join_result,join_cost,put_read,put_cost,(poll_list _ _).1,(poll_list _ _).2,
      fun a => (probe_path a r y x).1]
    refine ⟨trivial,?_⟩
    have t := linear_visits (List.finRange l) (fun i => (probePath (F i) r y x).cost+1)
      (2*(3*r+1)+3) (fun i => by rw [(probe_path _ _ _ _).2]; have := h i y; omega)
    rw [List.length_finRange] at t
    omega

def printMask (f : Fin n → Press n Bool) :=
  (spool f (List.finRange n)).thenDo fun l => deposit #[l.toArray]

theorem print_mask (f : Fin n → Press n Bool) (p : Fin n → Bool) {c : ℕ}
    (h : ∀ i, (f i).out = p i ∧ (f i).cost ≤ c) :
    (printMask f).out = bitRow p ∧ (printMask f).cost ≤ (c+1)*n+2 := by
  rw [printMask,press_result,press_cost,put_read,put_cost,spool_result]
  have t := spool_bound f (List.finRange n) (fun i => (h i).2)
  rw [List.length_finRange] at t
  exact ⟨by simp only [bitRow,List.ofFn_eq_map,fun i => (h i).1],Nat.succ_le_succ t⟩

def markJob (F : TrailStack n l) (a : SiteData n) (r : ℕ) (v : List (Fin n))
    (drop : Bool) (x : Fin n) :=
  (nearJob a r v x).join (cutJob F r v x) (fun b c => b && (if drop then c else !c))

def markLimit (l r m : ℕ) := 2*m+5+(2*(3*r+1)+3)*l

theorem mark_job (F : TrailStack n l) (a : SiteData n) (r : ℕ) (v : List (Fin n))
    (drop : Bool) (x : Fin n) (h : ShortStack F r) :
    (markJob F a r v drop x).out =
      (clusterBit a r v x && (if drop then cutBit F r v x else !cutBit F r v x)) ∧
    (markJob F a r v drop x).cost ≤ markLimit l r v.length := by
  rw [markJob,join_cost,join_result,(near_job _ _ _ _).1,(near_job _ _ _ _).2,
    (cut_job _ _ _ _ h).1]
  have := (cut_job F r v x h).2
  exact ⟨rfl,by unfold markLimit; omega⟩

theorem mask_limit (n l r : ℕ) (v : List (Fin n)) :
    (markLimit l r v.length+1)*n+3 ≤ memberScans n v + historyScans n l r := by
  rw [markLimit,memberScans,historyScans]
  simp only [mul_add,add_mul,mul_one,one_mul]
  ring_nf
  omega

end SparseFO
