module
public import SparseFO.PressRows

@[expose] public section
open Function Finset
namespace SparseFO
universe u

variable {n C : ℕ} {I J : Type} {A : Type u} [Fintype J] [DecidableEq J]

def pressBranch (ch : Press n (SourcePin n I)) (fork : SourcePin n I → A → A → A)
    (p q : Press n A) : Press n A :=
  ch.thenDo fun c => p.join q (fork c)

theorem tree_account (o : BinderOrder J) (ch : J → Press n (SourcePin n I))
    (pin : J → SourcePin n I) (fork : SourcePin n I → A → A → A) (size : A → ℕ)
    (jobs : (J → Bool) → Press n A) (f : (J → Bool) → A) (t : (J → Bool) → ℕ)
    (big : 1 ≤ C)
    (w : ∀ i, (ch i).out = pin i ∧ (ch i).cost ≤ C)
    (s : ∀ c p q, size (fork c p q) = 2+size p+size q)
    (h : ∀ b, (jobs b).out = f b ∧ (jobs b).cost ≤ t b + C*size (f b)) :
    let a := bindTable o (fun j => pressBranch (ch j) fork) jobs
    let y := bindTable o (fun j => fork (pin j)) f
    a.out = y ∧ a.cost ≤ (∑ b, t b) + C*size y := by
  have r (l : List J) (u : J → Bool) :
      let a := branchBits (fun j => pressBranch (ch j) fork) jobs l u
      let y := branchBits (fun j => fork (pin j)) f l u
      a.out = y ∧ a.cost ≤ branchBits (fun _ => (· + ·)) t l u + C*size y := by
    induction l generalizing u with
    | nil => exact h u
    | cons j l ih =>
      obtain ⟨e,v⟩ := ih (update u j true)
      obtain ⟨b,z⟩ := ih (update u j false)
      simp only [branchBits,pressBranch,press_result,press_cost,join_result,join_cost,
        (w j).1,e,b,s,mul_add]
      have := (w j).2
      exact ⟨trivial,by omega⟩
  have eq : bindTable o (fun _ => (· + ·)) t = ∑ b, t b :=
    bind_sum o _ _ id (fun _ _ _ => rfl)
  rw [← eq]
  exact r _ _

/-- Each named pin carries its own copy of the scanned directory. -/
def tagPin (j : I) (l : List (Fin n)) (x : Fin n) : SourcePin n I :=
  if h : l.length ≤ n then .get j (.named l h x) else .fixed false

def scanPin (j : I) (d : BitStore) (x : Fin n) :=
  (unpackMask n d).thenDo fun l => deposit (tagPin j l x)

theorem scan_pin (j : I) (d : BitStore) (x : Fin n) :
    (scanPin j d x).out = .get j (pinAt (readSet n d) x) ∧ (scanPin j d x).cost = 2*n+2 := by
  have h : (visibleNames (readSet n d)).length ≤ n := by
    rw [visible_length]; simpa using card_le_univ (readSet n d)
  rw [scanPin,press_result,put_read,press_names,tagPin,dite_eq_left h,
    press_cost,put_cost,(unpack_mask n d).2]
  exact ⟨rfl,rfl⟩

def pressChoice (o : BinderOrder J) (x : Fin n) (d : BitStore)
    (f : (J → Bool) → Bool) :=
  bindTable o (fun j => pressBranch (scanPin (o j) d x) CellMux.mux)
    fun a => deposit (CellMux.wire (.fixed (f a)))

theorem press_choice (o : BinderOrder J) (x : Fin n) (d : BitStore)
    (f : (J → Bool) → Bool) (big : 2*n+2 ≤ C) :
    let y := choiceCell o (fun j => namedTap o j (readSet n d) x) f
    (pressChoice o x d f).out = y ∧ (pressChoice o x d f).cost ≤ C*sockets y := by
  have h := tree_account o (fun j => scanPin (o j) d x) (fun j => namedTap o j (readSet n d) x)
    CellMux.mux sockets (fun a => deposit (.wire (.fixed (f a)))) (fun a => .wire (.fixed (f a)))
    (fun _ => 0) (C := C) (by omega) (fun j => ⟨(scan_pin (o j) d x).1,((scan_pin (o j) d x).2.le.trans big)⟩) mux_sockets (fun _ => ⟨rfl,by rw [put_cost,wire_sockets]; omega⟩)
  simp only [sum_const_zero,zero_add] at h
  exact h

def pressCombine (o : BinderOrder J) (x : Fin n) (d : BitStore)
    (jobs : J → Press n (Assembly n I)) (f : (J → Bool) → Bool) :=
  pressBank o jobs (pressSlots x d (fun i => pressChoice o i d f))

theorem press_combine (o : BinderOrder J) (x : Fin n) (d : BitStore)
    (jobs : J → Press n (Assembly n I)) (f : (J → Bool) → Bool)
    (src : J → Assembly n I) (a : J → ℕ)
    (w : ∀ i, Makes C (a i) (jobs i) (src i)) (big : 2*n+4 ≤ C) :
    Makes C (∑ i, a i) (pressCombine o x d jobs f) (numberedCombine o x (readSet n d) src f) := by
  have h := press_slots x d _ _ (fun i => press_choice o i d f (C := C) (by omega)) big
  exact press_bank o jobs _ src _ a w h (by omega)

theorem mux_positions (c : SourcePin n I) (p q : Assembly n I) :
    positions (.mux c p q) = 2+positions p+positions q := by
  cases c <;> rfl

end SparseFO
