module
public import SparseFO.PressBlock
public import SparseFO.PressTree

@[expose] public section
open Function Finset
namespace SparseFO


variable {n k m r C : ℕ} {g : BitStore} {E : Fin n → Fin n → Prop}

def PackedMask (n : ℕ) (d : BitStore) := ∃ S : Finset (Fin n), d = maskWord S

theorem packed_row (f : Fin n → Bool) : PackedMask n (bitRow f) :=
  ⟨univ.filter (fun i => f i = true),bit_row (by simp)⟩

def PressShortOrder (B : Array (List (Fin n))) (m : ℕ) :=
  m ≤ n ∧ (∑ i : Fin m, (memberList B i).length) ≤ n

theorem short_order (e : ShowsGraph g E) {d : BitStore} (h : PackedMask n d) (r : ℕ) :
    let B := traceBlocks n g d r
    PressShortOrder B.toArray B.length := by
  obtain ⟨S,rfl⟩ := h
  rw [trace_blocks e]
  let A := rankLayout E S r
  have t : (plainBlocks A).length = A.blocks.length := List.length_map _
  change PressShortOrder (plainBlocks A).toArray (plainBlocks A).length
  rw [t]
  have u : S.card ≤ n := by simpa using card_le_univ S
  unfold PressShortOrder
  simp only [member_list,List.length_map,blocks_sum]
  refine ⟨?_,u⟩
  have z : (∑ _ : BlockId A, 1) ≤ ∑ i : BlockId A, (A.blocks.get i).length :=
    sum_le_sum fun i _ => List.length_pos_of_ne_nil (block_head A.cut _ (List.get_mem _ i)).1
  rw [blocks_sum] at z
  simpa using z.trans u

def firstJob (m : ℕ) (f : Fin m → Press n Bool) :=
  (selectNames f (List.finRange m)).thenDo fun l => deposit l[0]?

theorem first_job (m : ℕ) (f : Fin m → Press n Bool) :
    (firstJob m f).out = firstBit m (fun i => (f i).out) ∧
    (firstJob m f).cost = (∑ i, ((f i).cost+1))+2 := by
  rw [firstJob,press_result,press_cost,put_read,put_cost,(select_names _ _).1,
    (select_names _ _).2,mapped_tally]
  exact ⟨rfl,rfl⟩

def memberJob (l : List (Fin n)) (x : Fin n) :=
  pollList (fun y => deposit (n := n) (x == y)) l

theorem member_job (l : List (Fin n)) (x : Fin n) :
    (memberJob l x).out = l.contains x ∧ (memberJob l x).cost = 2*l.length+1 := by
  rw [memberJob,(poll_list _ _).1,(poll_list _ _).2]
  exact ⟨Bool.eq_iff_iff.mpr (by simp [put_read]),by simp [put_cost,mul_comm]⟩

def ownerJob (m : ℕ) (B : Array (List (Fin n))) (x : Fin n) :=
  firstJob m fun i => memberJob (memberList B i) x

theorem owner_job (B : Array (List (Fin n))) (x : Fin n) (u : PressShortOrder B m) :
    (ownerJob m B x).out = ownerIndex m B x ∧ (ownerJob m B x).cost ≤ 4*n+2 := by
  rw [ownerJob,(first_job _ _).1,(first_job _ _).2]
  refine ⟨by simp only [fun i => (member_job i x).1,ownerIndex,memberList],?_⟩
  simp only [fun i => (member_job i x).2, sum_add_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one]
  obtain ⟨a,b⟩ := u
  omega

def routeJob (m : ℕ) (d : BitStore) (B : Array (List (Fin n))) (x : Fin n) :=
  (unpackMask n d).thenDo fun l =>
    (readOp (.bit d 0 x.val)).thenDo fun t =>
      ownerJob m B (if t then x else l[0]?.getD x)

theorem route_job (d : BitStore) (B : Array (List (Fin n))) (x : Fin n) (u : PressShortOrder B m) :
    (routeJob m d B x).out = routeIndex m d B x ∧ (routeJob m d B x).cost ≤ 6*n+4 := by
  simp only [routeJob,press_result,press_cost,op_read,op_cost,PressOp.read,PressOp.price,
    (unpack_mask n d).1,(unpack_mask n d).2]
  refine ⟨(owner_job B _ u).1,?_⟩
  apply le_trans (Nat.add_le_add_left (Nat.add_le_add_left (owner_job B _ u).2 _) _)
  omega

def deletionJob (a : BlockImage n) (x y : Fin n) (k : ℕ) :=
  firstJob k fun i => deposit (n := n) (some (a.pin x i) == some y)

theorem deletion_job (a : BlockImage n) (x y : Fin n) (g : BitStore) (k : ℕ) :
    (deletionJob a x y k).out = dropIndex (a.data g x k) y ∧
    (deletionJob a x y k).cost = 2*k+2 := by
  rw [deletionJob,(first_job _ _).1,(first_job _ _).2]
  exact ⟨rfl,by simp [put_cost,mul_comm]⟩

end SparseFO
