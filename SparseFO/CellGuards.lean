module
public import SparseFO.SplitArray
public import SparseFO.MatrixTuples

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
variable {I J X : Type} {n m : ℕ}

def LowSlot (i : Fin n) : Fin (2*n) := ⟨2*i.val,by omega⟩
def HighSlot (i : Fin n) : Fin (2*n) := ⟨2*i.val+1,by omega⟩

theorem two_slots {a b : Fin n} (e : a < b) :
    StrictMono ![a,b] := by
  intro i j lt
  fin_cases i <;> fin_cases j <;> first | exact e | exfalso; revert lt; decide

theorem paired_slots (i k : Fin n) (x y z : Fin (2*n))
    (a : x = LowSlot i ∨ x = HighSlot i) (b : y = LowSlot i ∨ y = HighSlot i)
    (c : z = LowSlot k ∨ z = HighSlot k) (eq : i = k → x = y) :
    ∃ (p q : Fin 2 → Fin (2*n)) (r s : Fin 2), StrictMono p ∧ StrictMono q ∧
      p r = x ∧ q r = y ∧ p s = z ∧ q s = z := by
  rcases lt_trichotomy i k with h|h|h
  · have lt (v) (g : v = LowSlot i ∨ v = HighSlot i) : v < z := by
      rcases g with rfl|rfl <;> rcases c with rfl|rfl <;>
        simp only [Fin.lt_def,LowSlot,HighSlot] <;> omega
    exact ⟨![x,z],![y,z],0,1,two_slots (lt x a),two_slots (lt y b),rfl,rfl,rfl,rfl⟩
  · have e := eq h
    subst k y
    have s : StrictMono ![LowSlot i,HighSlot i] :=
      two_slots (by simp [LowSlot,HighSlot])
    have in_pair (v) (g : v = LowSlot i ∨ v = HighSlot i) :
        ∃ r, ![LowSlot i,HighSlot i] r = v := by
      rcases g with rfl|rfl
      · exact ⟨0,rfl⟩
      exact ⟨1,rfl⟩
    obtain ⟨r,t⟩ := in_pair _ a
    obtain ⟨u,v⟩ := in_pair _ c
    exact ⟨_,_,r,u,s,s,t,t,v,v⟩
  have lt (v) (g : v = LowSlot i ∨ v = HighSlot i) : z < v := by
    rcases g with rfl|rfl <;> rcases c with rfl|rfl <;>
      simp only [Fin.lt_def,LowSlot,HighSlot] <;> omega
  exact ⟨![z,x],![z,y],1,0,two_slots (lt x a),two_slots (lt y b),rfl,rfl,rfl,rfl⟩

def CellGuard (R : (I → X) → (J → X) → X → Prop)
    (a : Bool × I → X) (b : Bool × J → X) (w : X) :=
  R (fun i => a (false,i)) (fun j => b (true,j)) w ∧
  ¬ R (fun i => a (true,i)) (fun j => b (true,j)) w ∧
  ¬ R (fun i => a (false,i)) (fun j => b (false,j)) w

theorem isolated_cells {L : ℕ → Type} {D : StructureOn L X} {M : Set X}
    {x : I → X} {y : J → X} {z : X} {R : (I → X) → (J → X) → X → Prop}
    [Finite I] [Finite J] (el : ElementaryBase D M)
    (fs : FinSatOver D M x y) (r : TernaryOver D M R) (hit : R x y z)
    (miss : ∀ b, InBase M b → ¬ R b y z)
    (both : ∀ b, InBase M b → ∀ w ∈ M, ¬ R b y w) (n m : ℕ) :
    ∃ (a : Fin n → Bool × I → X) (b : Fin m → Bool × J → X) (c : Fin n → Fin m → X),
    (∀ i j, c i j ∈ M ∧ ∃ u v, R u v (c i j)) ∧
    ∀ i j k l, CellGuard R (a i) (b j) (c k l) ↔ i = k ∧ j = l := by
  obtain ⟨s,t,g⟩ := slot_product (Fin 2 → Fin 2 → Fin 2 → Fin 2 → Prop) 2 2 (2*n) (2*m)
  obtain ⟨a,b,c,hc,e⟩ := witness_array el fs r hit miss both s t
  obtain ⟨u,v,mu,mv,_,f⟩ := g (fun p q i j k l => R (a (p i)) (b (q j)) (c (p k) (q l)))
  let A := fun i (z : Bool × I) => a (u (if z.1 then HighSlot i else LowSlot i)) z.2
  let B := fun j (z : Bool × J) => b (v (if z.1 then HighSlot j else LowSlot j)) z.2
  let C := fun i j => c (u (LowSlot i)) (v (HighSlot j))
  refine ⟨A,B,C,fun i j => ⟨hc _ _,_,_,(e _ _).1.1⟩,fun i j k l => ?_⟩
  constructor
  · rintro ⟨p,h,q⟩
    have avoid (x y) (ax : x = LowSlot i ∨ x = HighSlot i)
        (ay : y = LowSlot j ∨ y = HighSlot j)
        (ex : i = k → LowSlot i = x) (ey : j = l → HighSlot j = y) :
        R (a (u x)) (b (v y)) (C k l) := by
      obtain ⟨p₁,p₂,r₁,s₁,m₁,m₂,g₁,g₂,h₁,h₂⟩ :=
        paired_slots i k _ _ _ (.inl rfl) ax (.inl rfl) ex
      obtain ⟨q₁,q₂,r₂,s₂,n₁,n₂,k₁,k₂,l₁,l₂⟩ :=
        paired_slots j l _ _ _ (.inr rfl) ay (.inr rfl) ey
      have eq := congrFun (congrFun (congrFun (congrFun
        ((f p₁ q₁ m₁ n₁).trans (f p₂ q₂ m₂ n₂).symm) r₁) r₂) s₁) s₂
      simp only [comp_apply,g₁,g₂,h₁,h₂,k₁,k₂,l₁,l₂] at eq
      exact eq ▸ (show R (a (u (LowSlot i))) (b (v (HighSlot j))) (C k l) from p)
    constructor
    · by_contra no
      exact h (avoid _ _ (.inr rfl) (.inr rfl) (fun a => (no a).elim) fun _ => rfl)
    by_contra no
    exact q (avoid _ _ (.inl rfl) (.inl rfl) (fun _ => rfl) fun a => (no a).elim)
  rintro ⟨rfl,rfl⟩
  have low {d} (k : Fin d) : LowSlot k < HighSlot k := by simp [LowSlot,HighSlot]
  exact ⟨(e (u (LowSlot i)) (v (HighSlot j))).1.1,(e (u (LowSlot i)) (v (HighSlot j))).1.2 _ (mu (low i)),
    (e (u (LowSlot i)) (v (HighSlot j))).2 _ (mv (low j))⟩

end SparseFO
