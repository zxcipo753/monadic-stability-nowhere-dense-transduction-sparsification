module
public import SparseFO.CallFormulas
import all SparseFO.Role

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} {A : Bare L Unit → Prop} {X I J : Type}
  {D : StructureOn L X} {R T : Signal L I}
variable [Fintype I] [DecidableEq I] {k l : ℕ} {u q : I → Bare L Unit} {r : Bare L I}
  {g : I → Bare L (Fin k ⊕ Unit)} {d : I → ℕ}

def DistinctRows (D : StructureOn L X) (u : I → Bare L Unit) (r : Bare L I) :=
  ∀ i x y, InsideTag D (u i) x → InsideTag D (u i) y →
    ObjectRow (FlatMatrix D r) i x = ObjectRow (FlatMatrix D r) i y → x = y

omit [Fintype I] in
theorem eval_frozen (R : Matrix (fun _ : I => X)) (p : I → Fin k → X) (i : I)
    (w : X) (t : List I) (out : i ∉ t) (x : I → X) :
    Eval (ObjectRow R i w) p t x = Eval R p t (update x i w) := by
  induction t generalizing x with
  | nil => rfl
  | cons j t ih =>
    obtain ⟨ne,e⟩ := not_or.mp (mt List.mem_cons.mpr out)
    unfold Eval Promote
    apply congrArg Vote
    funext a
    unfold Line
    rw [ih e,update_comm (Ne.symm ne)]

variable {s : Finset I} {i : I}

theorem call_old_rank (img : ProfileData D u q r g l)
    (big : 2*(l^2+l) < k) (low : TypedRank D u r d) (room : 2^(d i+1)*l < k)
    (out : i ∉ s) :
    ¬ Tree (ObjectRow (FlatMatrix D (PromotedCall r g s)) i) (d i+1) (InsideTag D (u i)) := by
  intro tree
  let F := FlatMatrix D r
  apply low i
  refine stage_original big room F (ObjectRow F i) s.toList (nodup_toList _) ?_ ?_
  · intro w j hj a ha x
    have ne : j ≠ i := fun e => out (e ▸ mem_toList.mp hj)
    unfold Line ObjectRow
    simp only [update_comm ne]
    exact ha _
  refine carry_split Eq (fun x h => ⟨x,h,rfl⟩) ?_ tree
  rintro y ⟨w,_,t⟩
  obtain ⟨p,h,_⟩ := (call_formula D r g s (update y i w)).mp t
  refine ⟨⟨p,y,list_validity img h⟩,?_⟩
  rintro x _ _ rfl
  have a : HasLists D g s (update y i x) p := by
    intro j hj
    have ne : j ≠ i := fun e => out (e ▸ hj)
    simpa only [update_of_ne ne] using h j hj
  exact (iff_of_eq (eval_frozen F p i x _ (mt mem_toList.mp out) y)).trans
    (eval_call img big a (.refl _)).symm

abbrev ChosenList (D : StructureOn L X) (u : I → Bare L Unit) (r : Bare L I)
    (i : I) (k l : ℕ) := Subtype (LegalList (u i) r i k l X D)

def ListValue (D : StructureOn L X) (u : I → Bare L Unit) (r : Bare L I) (i : I)
    (k l : ℕ) (a : ChosenList D u r i k l) := Promote (FlatMatrix D r) i a.val

omit [Fintype I] in
theorem legal_rank_drop (sep : DistinctRows D u r) (low : TypedRank D u r d)
    (lp : 1 ≤ l) (room : 2^(d i+1)*l < k) :
    ¬ Tree (ListValue D u r i k l) (d i) (fun _ => True) := by
  let E := Subtype (InsideTag D (u i))
  let F := fun x : E => ObjectRow (FlatMatrix D r) i x.val
  let f : ChosenList D u r i k l → Fin k → E := fun a j => ⟨a.val j,a.property.1 j⟩
  have inj : Injective F := fun x y h => Subtype.ext (sep i _ _ x.property y.property h)
  have large : d i*l+1 < k := by
    have t : d i+1 ≤ 2^(d i+1) := Nat.lt_two_pow_self.le
    have m := Nat.mul_le_mul_right l t
    rw [Nat.succ_mul] at m
    omega
  apply promoted_rank inj f (fun a _ _ e => a.property.2.1 (congrArg Subtype.val e))
    (fun a z => a.property.2.2 z) large
  exact fun t => low i (push_decision_tree Subtype.val id (fun _ _ => rfl) t
    (fun x _ => x.property))

theorem call_new_rank (img : ProfileData D u q r g l) (sep : DistinctRows D u r)
    (lp : 1 ≤ l) (big : 2*(l^2+l) < k) (low : TypedRank D u r d)
    (room : 2^(d i+1)*l < k) (ins : i ∈ s) :
    ¬ Tree (ObjectRow (FlatMatrix D (PromotedCall r g s)) i) (d i) (InsideTag D (q i)) := by
  intro tree
  let t := (s.erase i).toList
  let F := FlatMatrix D r
  have nd : t.Nodup := nodup_toList _
  have out : i ∉ t := by simp [t]
  have perm : s.toList.Perm (i::t) := by
    have e := toList_insert (notMem_erase i s)
    rwa [insert_erase ins] at e
  have small : 2^d i*l < k :=
    lt_of_le_of_lt (Nat.mul_le_mul_right l (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) room
  apply legal_rank_drop sep low lp room
  refine stage_original big small F (ListValue D u r i k l) t nd ?_ ?_
  · intro a j hj b hb
    have ne : j ≠ i := fun e => out (e ▸ hj)
    exact (interchange big ne hb a.property.2.2).1
  refine carry_split (fun x a => RuleGraph D (g i) a.val x) ?_ ?_ tree
  · intro x hx
    obtain ⟨v,h⟩ := (img i).onto x hx
    exact ⟨⟨v,((img i).typed _ _ h).1⟩,trivial,h⟩
  rintro y ⟨w,_,hit⟩
  obtain ⟨p,h,_⟩ := (call_formula D r g s (update y i w)).mp hit
  let z := fun j => if j ∈ s then p j else fun _ => y j
  have valid (j) : Valid l F j (z j) := by
    unfold z
    split
    next m => exact list_validity img h j (mem_toList.mpr m)
    exact constant_valid (by omega) _ _ _ _
  refine ⟨⟨z,y,fun j _ => valid j⟩,?_⟩
  intro x a _ ha
  let b := update z i a.val
  have names : HasLists D g s (update y i x) b := by
    intro j hj
    by_cases e : j = i
    · subst j; simpa [b] using ha
    simpa only [b,z,update_of_ne e,ite_eq_left hj] using h j hj
  apply Iff.trans _ (eval_call img big names perm).symm
  change Eval (Promote F i a.val) z t y ↔ Promote (Eval F b t) i (b i) (update y i x)
  rw [← move_first big valid a.property.2.2 _ nd out,show b i = a.val by simp [b]]
  apply iff_of_eq
  apply congrArg Vote
  funext j
  unfold Line
  rw [update_idem]
  apply eval_restrict
  · intro j hj
    exact (update_of_ne (show j ≠ i from fun e => out (e ▸ hj)) _ z).symm
  exact fun _ _ => rfl

theorem call_rank (img : ProfileData D u q r g l) (sep : DistinctRows D u r)
    (lp : 1 ≤ l) (big : 2*(l^2+l) < k) (low : TypedRank D u r d)
    (pos : ∀ i, 1 ≤ d i) (room : ∀ i, 2^(d i+1)*l < k) (s : Finset I) :
    TypedRank D (NextRoles u q s) (PromotedCall r g s)
      (fun i => d i - if i ∈ s then 1 else 0) := by
  intro i
  by_cases h : i ∈ s
  · simp only [NextRoles,ite_eq_left h,Nat.sub_add_cancel (pos i)]
    exact call_new_rank img sep lp big low (room i) h
  simp only [NextRoles,ite_eq_right h,Nat.sub_zero]
  exact call_old_rank img big low (room i) h

end
end SparseFO

