module
public import SparseFO.FeeEquations

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} {h : ℕ} {U : Finset X} {l : List X} {x : X} {t : FeeTree X h} {f : X → ℕ}

def FeeSlot (U : Finset X) (x : X) (f : X → ℕ) : Option X → FeeKey X
  | none => none
  | some y => if y ∈ U ∧ x ≠ y then some (f y,y) else none

def TracksFees (U : Finset X) (x : X) (l : List X) (f : X → ℕ) (t : FeeTree X h) :=
  ValidFees t ∧ ∀ i < 2^h, ReadFee t 0 i = FeeSlot U x f l[i]?

def BlankFees (U : Finset X) (x : X) (l : List X) (h : ℕ) :=
  BuildFees (fun i => FeeSlot U x (fun _ => 0) l[i]?) h 0

theorem tracks_blank : TracksFees U x l (fun _ => 0) (BlankFees U x l h) :=
  ⟨build_valid _ _ _,fun i g => read_build _ _ _ _ (Nat.zero_le _) (by simpa)⟩

theorem tracks_update (z : TracksFees U x l f t) (P : X → X → Bool) (w : X → ℕ) (zs : List X) :
    TracksFees U x l (fun y => f y + ExtraFee P x w zs y) (BallAdds P x w l zs t).1 := by
  refine ⟨adds_valid _ _ _ _ _ z.1,?_⟩
  intro i a
  have eq := z.2 i a
  cases b : l[i]? with
  | none =>
    rw [b] at eq
    exact blank_stays _ _ _ _ _ _ _ a eq
  | some y =>
    rw [adds_read _ _ _ _ _ _ _ a _ b,eq,b]
    simp only [FeeSlot]
    split <;> rfl

theorem tracks_retire (z : TracksFees U x l f t) (nl : l.Nodup) (j : ℕ)
    (g : j < 2^h) {a : X} (m : l[j]? = some a) :
    TracksFees (U.erase a) x l f (Disable t 0 j) := by
  refine ⟨disable_valid z.1 _ _,?_⟩
  intro i p
  rw [read_disable _ _ _ _ (Nat.zero_le _) (by simpa) (Nat.zero_le _) (by simpa),z.2 i p]
  split
  · subst i
    simp [m,FeeSlot]
  rename_i d
  cases b : l[i]? with
  | none => rfl
  | some y =>
    have ne : y ≠ a := by
      intro e
      subst y
      obtain ⟨u,c⟩ := List.getElem?_eq_some_iff.mp b
      obtain ⟨v,k⟩ := List.getElem?_eq_some_iff.mp m
      exact d (nl.getElem_inj_iff.mp (c.trans k.symm))
    simp [FeeSlot,ne]

theorem tracks_min (z : TracksFees U x l f t) (m : U ⊆ l.toFinset) (p : l.length ≤ 2^h)
    {y : X} (u : y ∈ U) (d : x ≠ y) :
    ∃ a ∈ U, x ≠ a ∧ RootFee t = some (f a,a) ∧ f a ≤ f y := by
  obtain ⟨j,b⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp (m u))
  have lt := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp b).choose p
  obtain ⟨⟨i,_,s,e⟩,v⟩ := min_fee z.1 0
  rw [zero_add] at s v
  have r := v j (Nat.zero_le _) lt
  rw [z.2 j lt,b,FeeSlot,ite_eq_left ⟨u,d⟩] at r
  obtain ⟨w,a,n,k⟩ := r _ _ rfl
  rw [z.2 i s,n] at e
  cases c : l[i]? with
  | none => rw [c,FeeSlot] at e; contradiction
  | some b =>
    rw [c,FeeSlot] at e
    split at e
    · rename_i g
      cases e
      exact ⟨_,g.1,g.2,n,k⟩
    contradiction

end
end SparseFO
