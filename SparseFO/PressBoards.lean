module
public import SparseFO.PressBlock
public import SparseFO.DispatchVisits

@[expose] public section
open Function Finset
namespace SparseFO
universe u

variable {n l : ℕ}

theorem list_members (B : List (List (Fin n))) (f : List (Fin n) → ℕ) :
    ∑ i : Fin B.length, f (memberList B.toArray i) = (B.map f).sum := by
  have u : (List.finRange B.length).map (fun i => memberList B.toArray i) = B := by
    apply List.ext_getElem
    · simp
    intro i h t
    simp [memberList]
  rw [← mapped_tally]
  have v := congrArg (List.map f) u
  rw [List.map_map] at v
  exact congrArg List.sum v

def fillBlocks (g : BitStore) (F : TrailStack n l) (a : SiteData n) (r b : ℕ)
    (B : List (List (Fin n))) :=
  fillBank fun i : Fin B.length => drawBlock g F a r b (memberList B.toArray i)

def clusterBank (g : BitStore) (a : SiteData n) (r b : ℕ) (B : List (List (Fin n))) :=
  ∑ i : Fin B.length, clusterReads g a r b (memberList B.toArray i)

theorem fill_blocks (g : BitStore) (F : TrailStack n l) (a : SiteData n) (r b : ℕ)
    (B : List (List (Fin n))) (h : ShortStack F r) :
    (fillBlocks g F a r b B).out =
        (fun i => blockImage g F a r b (memberList B.toArray i)) ∧
    (fillBlocks g F a r b B).cost ≤ clusterBank g a r b B +
      3*((B.map (memberScans n)).sum + (B.map fun _ => historyScans n l r).sum)+1 := by
  rw [fillBlocks,bank_result,bank_cost]
  refine ⟨funext fun i => (draw_image _ _ _ _ _ _ h).1,?_⟩
  apply Nat.succ_le_succ
  have u := sum_le_sum (s := univ) (fun (i : Fin B.length) _ =>
    (draw_image g F a r b (memberList B.toArray i) h).2)
  conv at u =>
    rhs
    rw [sum_add_distrib,← mul_sum,sum_add_distrib,list_members B (memberScans n),
      list_members B (fun _ => historyScans n l r)]
  exact u

def withBoards {A : Type u} (g d : BitStore) (F : TrailStack n l) (r b : ℕ)
    (k : (B : List (List (Fin n))) → SiteData n → (Fin B.length → BlockImage n) → Press n A) :=
  (readOp (.site g d (siteCode (3*r)))).thenDo fun a =>
    (readOp (.order g d r)).thenDo fun B =>
      (fillBlocks g F a r b B).thenDo (k B a)

theorem with_boards {A : Type u} (g d : BitStore) (F : TrailStack n l) (r b : ℕ)
    (k : (B : List (List (Fin n))) → SiteData n → (Fin B.length → BlockImage n) → Press n A)
    (h : ShortStack F r) :
    let a := (siteCode (3*r)).eval n g d
    let B := traceBlocks n g d r
    let result := k B a (fun i => blockImage g F a r b (memberList B.toArray i))
    (withBoards g d F r b k).out = result.out ∧
    (withBoards g d F r b k).cost ≤
      8*(forkVisits n g d l r + clusterBank g a r b B) + result.cost := by
  intro a B result
  obtain ⟨eq,u⟩ := fill_blocks g F a r b B h
  simp only [withBoards,press_result,press_cost,op_read,op_cost,PressOp.read,PressOp.price]
  unfold a B at eq u
  rw [eq]
  refine ⟨rfl,?_⟩
  unfold result a B forkVisits
  dsimp only
  omega

end SparseFO
