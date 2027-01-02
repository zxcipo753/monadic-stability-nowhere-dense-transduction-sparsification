module
public import SparseFO.GreedyLists

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
section

abbrev FeeKey (X : Type) := Option (ℕ × X)
variable {X : Type} {h : ℕ}

def RaiseKey (d : ℕ) : FeeKey X → FeeKey X
  | none => none
  | some (w,x) => some (w+d,x)

def Cheaper : FeeKey X → FeeKey X → FeeKey X
  | none,k => k
  | k,none => k
  | some (u,x),some (v,y) => if u ≤ v then some (u,x) else some (v,y)

def Beats (u v : FeeKey X) :=
  ∀ w y, v = some (w,y) → ∃ d x, u = some (d,x) ∧ d ≤ w

theorem beats_self (k : FeeKey X) : Beats k k :=
  fun w y e => ⟨w,y,e,le_rfl⟩

theorem beats_trans {u v t : FeeKey X} (a : Beats u v) (b : Beats v t) : Beats u t := by
  intro w y e
  obtain ⟨n,z,r,l⟩ := b w y e
  obtain ⟨m,x,p,q⟩ := a n z r
  exact ⟨m,x,p,q.trans l⟩

theorem cheaper_spec (a b : FeeKey X) :
    (Cheaper a b = a ∨ Cheaper a b = b) ∧ Beats (Cheaper a b) a ∧ Beats (Cheaper a b) b := by
  rcases a with _|⟨u,x⟩ <;> rcases b with _|⟨v,y⟩ <;> simp [Cheaper,Beats]
  split <;> simp_all
  omega

theorem beats_raise {a b : FeeKey X} (d : ℕ) (q : Beats a b) :
    Beats (RaiseKey d a) (RaiseKey d b) := by
  intro w y e
  rcases b with _ | ⟨v,z⟩
  · contradiction
  obtain ⟨u,x,r,t⟩ := q _ _ rfl
  cases e
  exact ⟨_,_,by rw [r]; rfl,Nat.add_le_add_right t d⟩

theorem raise_sum (d u : ℕ) (k : FeeKey X) :
    RaiseKey d (RaiseKey u k) = RaiseKey (d+u) k := by
  rcases k with _|⟨v,x⟩
  · rfl
  simp only [RaiseKey,add_assoc,add_comm u d]

/-- At a fork the stored minimum is measured before applying the
pending increment. The children retain their own pending increments. -/
inductive FeeTree (X : Type) : ℕ → Type where
  | tip (k : FeeKey X) : FeeTree X 0
  | fork {h : ℕ} (d : ℕ) (k : FeeKey X) (l r : FeeTree X h) : FeeTree X (h+1)

def RootFee : {h : ℕ} → FeeTree X h → FeeKey X
  | _,.tip k => k
  | _,.fork d k _ _ => RaiseKey d k

def ValidFees : {h : ℕ} → FeeTree X h → Prop
  | _,.tip _ => True
  | _,.fork _ k l r => k = Cheaper (RootFee l) (RootFee r) ∧ ValidFees l ∧ ValidFees r

def ReadFee : {h : ℕ} → FeeTree X h → ℕ → ℕ → FeeKey X
  | _,.tip k,_,_ => k
  | _,@FeeTree.fork _ h d _ l r,o,i => RaiseKey d
      (if i < o+2^h then ReadFee l o i else ReadFee r (o+2^h) i)

def PackFees (d : ℕ) (l r : FeeTree X h) : FeeTree X (h+1) :=
  .fork d (Cheaper (RootFee l) (RootFee r)) l r

theorem valid_pack {l r : FeeTree X h} (d : ℕ) (a : ValidFees l) (b : ValidFees r) :
    ValidFees (PackFees d l r) := ⟨rfl,a,b⟩

end
end SparseFO
