module
public import SparseFO.BatchCuts

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {P : BoxTest} {t b n i j l x y : ℕ}
abbrev Pins := Finset (ℕ × ℕ)

def InBlock (b i j : ℕ) (u v : Finset ℕ) : Pins :=
  (u ×ˢ v).image fun z => (b*i+z.1,b*j+z.2)

theorem pin_budget (b i j : ℕ) (u v : Finset ℕ) :
    (InBlock b i j u v).card ≤ u.card * v.card :=
  card_image_le.trans (le_of_eq (card_product _ _))

theorem in_block {u v : Finset ℕ} {r : ℕ} (a : l ∈ u) (c : r ∈ v) :
    (b*i+l,b*j+r) ∈ InBlock b i j u v :=
  mem_image.mpr ⟨(l,r),mem_product.mpr ⟨a,c⟩,rfl⟩

theorem batch_hit (p : 0 < b) (h : Widens P) (lb : l < b)
    (xy : x ≤ y) (a : x/b ≤ j) (c : j ≤ y/b)
    (w : P (b*i+l) (b*i+l) x y)
    {s : Finset ℕ}
    (cut : ∀ u v, u ≤ v → v < b → P (b*i) (Tip b i) (b*j+u) (b*j+v) →
      ∃ z ∈ s, u ≤ z ∧ z ≤ v) :
    ∃ z ∈ insert 0 (insert (b-1) s), x ≤ b*j+z ∧ b*j+z ≤ y := by
  have e := batch_bounds p x
  have f := batch_bounds p y
  have g := tip_mono b a
  have k := Nat.mul_le_mul_left b c
  unfold Tip at *
  by_cases lft : x ≤ b*j
  · exact ⟨0,by simp,by omega,by omega⟩
  by_cases rgt : b*j+(b-1) ≤ y
  · exact ⟨b-1,by simp,by omega,rgt⟩
  obtain ⟨z,m,u,v⟩ := cut (x-b*j) (y-b*j) (by omega) (by omega)
    (h _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) w)
  exact ⟨z,by simp [m],by omega,by omega⟩

def PinsCover (P : BoxTest) (n : ℕ) (s : Pins) :=
  ∀ i x y, i < n → x ≤ y → y < n → P i i x y →
    ∃ z, (i,z) ∈ s ∧ x ≤ z ∧ z ≤ y

def Repairs (b n : ℕ) (s : ℕ → Finset ℕ) (rev : Bool) : Pins :=
  (range n).biUnion fun i => (s i).biUnion fun j =>
    if rev then InBlock b j i (range b) (range b) else InBlock b i j (range b) (range b)

theorem repairs_card {s : ℕ → Finset ℕ} {m : ℕ} (b n : ℕ) (r : Bool) (h : ∀ i, (s i).card ≤ m) :
    (Repairs b n s r).card ≤ n * (m * (b*b)) := by
  unfold Repairs
  refine (union_budget (m := m*(b*b)) ?_).trans (by rw [card_range])
  intro i
  refine (union_budget (m := b*b) ?_).trans (Nat.mul_le_mul_right _ (h i))
  intro j
  split
  · simpa using pin_budget b j i (range b) (range b)
  simpa using pin_budget b i j (range b) (range b)

theorem repair_hit (p : 0 < b) (lb : l < b) (xy : x ≤ y) (a : x/b ≤ j) (c : j ≤ y/b) :
    ∃ z, (b*i+l,z) ∈ InBlock b i j (range b) (range b) ∧ x ≤ z ∧ z ≤ y := by
  obtain ⟨z,m,g⟩ := batch_point p xy a c
  exact ⟨_,in_block (mem_range.mpr lb) (mem_range.mpr m),g⟩

theorem coarse_pin (p : 0 < b) (w : Widens P) {s : Pins} (c : PinsCover (Batch b P) n s)
    (lb : l < b) (a : i < n) (xy : x ≤ y) (d : y < b*n) (g : P (b*i+l) (b*i+l) x y) :
    ∃ j, (i,j) ∈ s ∧ x/b ≤ j ∧ j ≤ y/b := by
  exact c i _ _ a (Nat.div_le_div_right xy) (batch_index p d)
    (w _ _ _ _ _ _ _ _ (Nat.le_add_right _ _) (by unfold Tip; omega)
      (batch_bounds p x).1 (batch_bounds p y).2 g)

end
end SparseFO
