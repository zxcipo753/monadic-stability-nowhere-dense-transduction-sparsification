module
public import SparseFO.StoredQuestions

@[expose] public section
open Function Finset
namespace SparseFO
open scoped Classical
noncomputable section
variable {n k m l Q : ℕ} {P I J : Type} {E : Fin n → Fin n → Prop} {g : BitStore}
    {S C T : Finset (Fin n)}

def siteBall (g : BitStore) (S : Finset (Fin n)) (b : ℕ) : ℕ → Fin n → Fin n → Bool :=
  if S.Nonempty then ((siteCode b).eval n g (maskWord S)).bit else fun _ _ _ => false

theorem site_ball (e : ShowsGraph g E) (S : Finset (Fin n)) {b r : ℕ} (v : r ≤ b) :
    siteBall g S b r = rankBall E S r := by
  funext x y
  rw [siteBall]
  split
  · exact site_value e S b r v x y
  next h =>
    have z := not_nonempty_iff_eq_empty.mp h
    simp [z,rankBall]

def siteBlock (g : BitStore) (b : ℕ) (d : CutNames C T k) : BlockData n k :=
  ⟨C,T,d.point,fun x y => readStore g x.val y.val,siteBall g C b⟩

theorem site_frozen (e : ShowsGraph g E) {b : ℕ} (u : Span Q ≤ b) (d : CutNames C T k)
    (f : PinMap n J P) :
    freezePins (Q := Q) (siteBlock g b d) f = freezePins (Q := Q) (rankBlock E d) f := by
  funext i x
  cases i with
  | old | member | same => rfl
  | neighbor z =>
    have r : readStore g x.val (d.point z).val = decide (E x (d.point z)) :=
      Bool.eq_iff_iff.mpr ((e x _).trans decide_eq_true_iff.symm)
    simp only [freezePins,siteBlock,rankBlock,r]
  | ball z r =>
    simp only [freezePins,siteBlock,rankBlock,site_ball e C (Nat.le_trans (Nat.le_of_lt_succ r.isLt) u)]

theorem site_fork [Fintype I] [Fintype J] (e : ShowsGraph g E) {b : ℕ} (u : Span Q ≤ b)
    (x₀ : Fin n) (S : Finset (Fin n)) {C T : I → Finset (Fin n)}
    (d : ∀ i, CutNames (C i) (T i) k) (route : Fin n → I) (which : Fin n → Option (Fin k))
    (src : J → Assembly n P) (sub : I → Option (Fin k) → ReplyBits J k Q →
      PinMap n (Frozen J k Q) (Fin (Fintype.card J)) → Assembly n (Fin (Fintype.card J))) :
    forkPanel x₀ S (fun i => siteBlock g b (d i)) route which src sub =
      forkPanel x₀ S (fun i => rankBlock E (d i)) route which src sub := by
  simp only [forkPanel,replyPanel,site_frozen e u]
  rfl

end
end SparseFO
