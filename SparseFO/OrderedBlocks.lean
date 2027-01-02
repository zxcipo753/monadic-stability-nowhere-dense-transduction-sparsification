module
public import SparseFO.BallOrdering
public import SparseFO.DistantRows

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} {G : X → X → Prop} {r : ℕ} {l : List X} {B : List (List X)}

def Begins (q : X → Prop) : List X → Prop
  | [] => False
  | v :: _ => q v

theorem initial_piece (q : X → Prop) (l : List X) :
    ∃ a b, l = a ++ b ∧ (∀ x ∈ a, q x) ∧ ¬ Begins q b := by
  induction l with
  | nil => exact ⟨[],[],rfl,by simp,by simp [Begins]⟩
  | cons v l ih =>
    by_cases h : q v
    · obtain ⟨a,b,rfl,i,j⟩ := ih
      exact ⟨v::a,b,rfl,fun x t => (List.mem_cons.mp t).elim (fun e => e.symm ▸ h) (i x),j⟩
    exact ⟨[],v::l,rfl,by simp,h⟩

inductive BallBlocks (G : X → X → Prop) (r : ℕ) : List X → List (List X) → Prop where
  | done : BallBlocks G r [] []
  | step (v : X) (a b : List X) (B : List (List X))
      (near : ∀ x ∈ a, ClosedBall G (2*r) v x) (stop : ¬ Begins (ClosedBall G (2*r) v) b)
      (tail : BallBlocks G r b B) : BallBlocks G r ((v :: a) ++ b) ((v :: a) :: B)

theorem blocks_exist (G : X → X → Prop) (r : ℕ) (l : List X) :
    ∃ B, BallBlocks G r l B := by
  suffices ∀ n, ∀ u : List X, u.length ≤ n → ∃ B, BallBlocks G r u B from this _ l le_rfl
  intro n
  induction n with
  | zero =>
    intro u h
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    exact e.symm ▸ ⟨_,.done⟩
  | succ n ih =>
    rintro (_|⟨v,l⟩) h
    · exact ⟨_,.done⟩
    obtain ⟨a,b,rfl,near,stop⟩ := initial_piece (ClosedBall G (2*r) v) l
    simp only [List.length_cons,List.length_append] at h
    obtain ⟨B,m⟩ := ih b (by omega)
    exact ⟨_,.step v a b B near stop m⟩

def Enlarged (G : X → X → Prop) (r : ℕ) (a : List X) (z : X) :=
  ∃ v ∈ a, ClosedBall G r v z

theorem blocks_partition (h : BallBlocks G r l B) : B.flatten = l := by
  induction h with
  | done => rfl
  | step _ _ _ _ _ _ _ ih => rw [List.flatten_cons,ih]

theorem block_radius (h : BallBlocks G r l B) :
    ∀ a ∈ B, ∃ v ∈ a, ∀ z, Enlarged G r a z → ClosedBall G (3*r) v z := by
  induction h with
  | done => simp
  | step v a b B near _ _ ih =>
    intro u t
    rcases List.mem_cons.mp t with e|m
    · subst u
      refine ⟨v,by simp,?_⟩
      rintro z ⟨y,hy,d⟩
      rcases List.mem_cons.mp hy with eq|m
      · subst y
        exact within_longer d (by omega)
      exact path_plus (near y m) d (by omega)
    exact ih u m

theorem block_cover (h : BallBlocks G r l B) (x : X) (hx : x ∈ l) :
    ∃ a ∈ B, ∀ z, ClosedBall G r x z → Enlarged G r a z := by
  rw [← blocks_partition h] at hx
  obtain ⟨a,m,t⟩ := List.mem_flatten.mp hx
  exact ⟨a,m,fun _ p => ⟨x,t,p⟩⟩

end
end SparseFO
