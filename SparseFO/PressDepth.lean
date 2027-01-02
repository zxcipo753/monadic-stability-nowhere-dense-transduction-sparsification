module
public import SparseFO.PressBlock
public import SparseFO.WalkBudget

@[expose] public section
open Function Finset
namespace SparseFO


variable {n l : ℕ}

def tallest {X : Type} (f : X → Press n ℕ) : List X → Press n ℕ
  | [] => deposit 0
  | i::l => (f i).join (tallest f l) max

theorem tallest_jobs {X : Type} (f : X → Press n ℕ) (r : X → RecordList) (t : X → ℕ)
    (h : ∀ i, (f i).out = (r i).1 ∧ (f i).cost+1 ≤ t i) (l : List X) :
    (tallest f l).out = maxHeight (l.map r) ∧ (tallest f l).cost ≤ (l.map t).sum+1 := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i l ih =>
    rw [tallest,join_result,join_cost,ih.1,(h i).1,List.map_cons,List.map_cons,List.sum_cons]
    have := (h i).2
    have := ih.2
    exact ⟨rfl,by omega⟩

def depthTask (g : BitStore) (r : ℕ) : ℕ → {l : ℕ} → TrailStack n l → BitStore → Press n ℕ
  | 0,_,_,_ => deposit 0
  | k+1,_,F,d =>
    (scanLive n d).thenDo fun live =>
      if live then
        (readOp (.site g d (siteCode (3*r)))).thenDo fun a =>
          (readOp (.order g d r)).thenDo fun B =>
            (tallest (fun v : List (Fin n) =>
              match v.head? with
              | none => deposit 0
              | some x =>
                let G := Fin.lastCases (motive := fun _ => Footprint n) ⟨x,a⟩ F
                (printMask (markJob F a r v false)).thenDo fun w =>
                  depthTask g r k G w) B).thenDo fun z => deposit (1+z)
      else deposit 0

theorem depth_task (g : BitStore) (r k : ℕ) (F : TrailStack n l) (d : BitStore)
    (h : ShortStack F r) :
    (depthTask g r k F d).out = (walkMasks g r k F d).1 ∧
    (depthTask g r k F d).cost ≤ 8*walkVisits g r k F d := by
  induction k generalizing l d with
  | zero => exact ⟨rfl,by rw [depthTask,put_cost,walkVisits]; decide⟩
  | succ k ih =>
    rw [depthTask,walkMasks,walkVisits,press_result,press_cost,(scan_live n d).1,(scan_live n d).2]
    split
    next live =>
      let a := (siteCode (3*r)).eval n g d
      let B := traceBlocks n g d r
      let G := fun x => Fin.lastCases (motive := fun _ => Footprint n) ⟨x,a⟩ F
      let job := fun v : List (Fin n) =>
        match v.head? with
        | none => deposit (n := n) 0
        | some x => (printMask (markJob F a r v false)).thenDo fun w => depthTask g r k (G x) w
      let recs := fun v : List (Fin n) =>
        match v.head? with
        | none => ((0,[]) : RecordList)
        | some x => addCluster (bitRow (clusterBit a r v)) (walkMasks g r k (G x) (keepBits F a r v))
      let load := fun v : List (Fin n) =>
        match v.head? with
        | none => 1
        | some x => historyScans n l r + walkVisits g r k (G x) (keepBits F a r v)
      have step (v : List (Fin n)) : (job v).out = (recs v).1 ∧
          (job v).cost+1 ≤ 8*(memberScans n v + load v) := by
        unfold job recs load
        cases v.head? with
        | none => exact ⟨rfl,by simp only [put_cost]; omega⟩
        | some x =>
          have s : ShortStack (G x) r := push_short F h g d x
          obtain ⟨q,w⟩ := ih (G x) (keepBits F a r v) s
          have p := print_mask (markJob F a r v false) _ (fun i => mark_job F a r v false i h)
          have eq : (printMask (markJob F a r v false)).out = keepBits F a r v := p.1
          simp only [press_result,press_cost,eq]
          have := mask_limit n l r v
          have := p.2
          exact ⟨q,by omega⟩
      obtain ⟨eq,time⟩ := tallest_jobs job recs _ step B
      have sum (L : List (List (Fin n))) :
          (L.map (fun v => 8*(memberScans n v+load v))).sum =
          8*((L.map (memberScans n)).sum + (L.map load).sum) := by
        induction L with
        | nil => simp
        | cons v L u => rw [List.map_cons,List.sum_cons,u,List.map_cons,List.sum_cons,
            List.map_cons,List.sum_cons]; omega
      rw [sum] at time
      simp only [press_result,press_cost,op_read,op_cost,PressOp.read,PressOp.price,put_read,put_cost]
      refine ⟨congrArg (1+·) eq,?_⟩
      change 2*n+2+(_+(_+((tallest job B).cost+1))) ≤
        8*(n+1+(_+(_+(B.map (memberScans n)).sum)+(B.map load).sum))
      omega
    exact ⟨rfl,by rw [put_cost]; omega⟩

def fullRow (n : ℕ) := printMask (fun _ : Fin n => deposit true)

theorem full_row (n : ℕ) :
    (fullRow n).out = bitRow (fun _ : Fin n => true) ∧ (fullRow n).cost ≤ 2*n+2 :=
  print_mask _ _ (c := 1) (fun _ => ⟨rfl,le_rfl⟩)

def findHeight (n : ℕ) (g : BitStore) (r : ℕ) :=
  (fullRow n).thenDo fun d => depthTask g r n (l := 0) Fin.elim0 d

theorem find_height (n : ℕ) (g : BitStore) (r : ℕ) :
    (findHeight n g r).out = (graphWalk n g r).1 ∧
    (findHeight n g r).cost ≤ 8*graphWalkVisits n g r := by
  rw [findHeight,press_result,press_cost,(full_row n).1,graphWalkVisits]
  have t := depth_task (n := n) g r n (l := 0) Fin.elim0 (bitRow fun _ : Fin n => true)
    (fun i => i.elim0)
  have := (full_row n).2
  exact ⟨t.1,by have := t.2; omega⟩

end SparseFO
