module
public import SparseFO.Vote

@[expose] public section
namespace SparseFO

variable {I : Type} {X : I → Type} [DecidableEq I] {k L : ℕ}

abbrev Matrix (X : I → Type) := ((i : I) → X i) → Prop
abbrev Lists (X : I → Type) (k : ℕ) := (i : I) → Fin k → X i

def Line (R : Matrix X) (i : I) (l : Fin k → X i) (x : (j : I) → X j) : Fin k → Prop :=
  fun a => R (Function.update x i (l a))

def Valid (L : ℕ) (R : Matrix X) (i : I) (l : Fin k → X i) :=
  ∀ x, Regular L (Line R i l x)

def Promote (R : Matrix X) (i : I) (l : Fin k → X i) : Matrix X :=
  fun x => Vote (Line R i l x)

def Eval (R : Matrix X) (p : Lists X k) : List I → Matrix X
  | [] => R
  | i::s => Promote (Eval R p s) i (p i)

theorem interchange (big : 2 * (L^2 + L) < k) {R : Matrix X}
    {i j : I} (ne : i ≠ j) {a : Fin k → X i} {b : Fin k → X j}
    (ha : Valid L R i a) (hb : Valid L R j b) :
    Valid L (Promote R j b) i a ∧
    Promote (Promote R j b) i a = Promote (Promote R i a) j b := by
  have step (x : (i : I) → X i) :
      Regular L (Line (Promote R j b) i a x) ∧
      Promote (Promote R j b) i a x = Promote (Promote R i a) j b x := by
    let D := fun u v => R (Function.update (Function.update x i (a u)) j (b v))
    have row (u) : Regular L (D u) := hb _
    have col (v) : Regular L (fun u => D u v) := by
      simp only [D,Function.update_comm ne]
      exact ha _
    have r := majority_grid big D row col
    refine ⟨r.1,r.2.trans ?_⟩
    unfold Promote Line
    simp only [D,Function.update_comm ne]
  exact ⟨fun x => (step x).1,funext fun x => (step x).2⟩

theorem remaining_valid (big : 2 * (L^2 + L) < k) {R : Matrix X}
    {p : Lists X k} (h : ∀ j, Valid L R j (p j)) {i : I} {a : Fin k → X i}
    (ha : Valid L R i a) (s : List I) (nd : s.Nodup) (fresh : i ∉ s) :
    Valid L (Eval R p s) i a := by
  induction s generalizing i with
  | nil => exact ha
  | cons j s ih =>
    obtain ⟨nj,ns⟩ := List.nodup_cons.mp nd
    obtain ⟨ne,ni⟩ := not_or.mp (mt List.mem_cons.mpr fresh)
    exact (interchange big ne (ih ha ns ni) (ih (h j) ns nj)).1

theorem order_independent (big : 2 * (L^2 + L) < k) {R : Matrix X}
    {p : Lists X k} (h : ∀ j, Valid L R j (p j)) {s t : List I}
    (perm : s.Perm t) (nd : s.Nodup) : Eval R p s = Eval R p t := by
  induction perm with
  | nil => rfl
  | cons i _ ih => rw [Eval,Eval,ih (List.nodup_cons.mp nd).2]
  | swap i j s =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    obtain ⟨c,d⟩ := List.nodup_cons.mp b
    obtain ⟨e,f⟩ := not_or.mp (mt List.mem_cons.mpr a)
    exact (interchange big e (remaining_valid big h (h j) s d f)
      (remaining_valid big h (h i) s d c)).2
  | trans perm _ ih ig => exact (ih nd).trans (ig (perm.nodup_iff.mp nd))

theorem move_first (big : 2 * (L^2 + L) < k) {R : Matrix X}
    {p : Lists X k} (h : ∀ j, Valid L R j (p j)) {i : I} {a : Fin k → X i}
    (ha : Valid L R i a) (s : List I) (nd : s.Nodup) (fresh : i ∉ s) :
    Promote (Eval R p s) i a = Eval (Promote R i a) p s := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    obtain ⟨nj,ns⟩ := List.nodup_cons.mp nd
    obtain ⟨ne,ni⟩ := not_or.mp (mt List.mem_cons.mpr fresh)
    rw [Eval,Eval,(interchange big ne (remaining_valid big h ha s ns ni)
      (remaining_valid big h (h j) s ns nj)).2,ih ns ni]

/-- Arbitrarily many simultaneous changes of representatives. Equality is
required only on tests in the original sorts. -/
theorem profile_independent (big : 2 * (L^2 + L) < k) {R : Matrix X}
    {p q : Lists X k} (hp : ∀ i, Valid L R i (p i)) (hq : ∀ i, Valid L R i (q i))
    (s : List I) (nd : s.Nodup)
    (eq : ∀ i ∈ s, Promote R i (p i) = Promote R i (q i)) :
    Eval R p s = Eval R q s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    obtain ⟨fresh,ns⟩ := List.nodup_cons.mp nd
    rw [Eval,Eval,ih ns (fun j hj => eq j (List.mem_cons_of_mem _ hj)),
      move_first big hq (hp i) _ ns fresh,move_first big hq (hq i) _ ns fresh,
      eq i (List.mem_cons_self ..)]

theorem eval_restrict (R : Matrix X) {p q : Lists X k} (s : List I)
    (same : ∀ i ∈ s, p i = q i) {x y : (i : I) → X i} (fixed : ∀ i ∉ s, x i = y i) :
    Eval R p s x = Eval R q s y := by
  induction s generalizing x y with
  | nil => rw [show x = y from funext (fun i => fixed _ (by simp)),Eval,Eval]
  | cons i s ih =>
    rw [Eval,Eval,same i (by simp)]
    apply congrArg Vote
    funext j
    apply ih (fun u hu => same u (List.mem_cons_of_mem _ hu))
    intro u hu
    by_cases e : u = i
    · subst u
      simp
    · rw [Function.update_of_ne e,Function.update_of_ne e]
      exact fixed u (by simp [e,hu])

theorem constant_valid (pos : 0 < k) (R : Matrix X) (L : ℕ) (i : I) (a : X i) :
    Valid L R i (fun _ : Fin k => a) := by
  classical
  intro x
  change Regular L (fun _ : Fin k => R (Function.update x i a))
  by_cases h : R (Function.update x i a)
  · have g : k < 2*k := by omega
    simp [Regular,Errors,Vote,h,g]
  · simp [Regular,Errors,Vote,h]

/-- S5.2 on representatives. No validity assumption on any unused list, and
the original entry at every promoted position is immaterial. -/
theorem simultaneous (big : 2*(L^2+L) < k) {R : Matrix X} {p q : Lists X k}
    {s t : List I} (nd : s.Nodup) (perm : s.Perm t)
    (hp : ∀ i ∈ s, Valid L R i (p i)) (hq : ∀ i ∈ s, Valid L R i (q i))
    (eq : ∀ i ∈ s, Promote R i (p i) = Promote R i (q i))
    {x y : (i : I) → X i} (fixed : ∀ i ∉ s, x i = y i) :
    Eval R p s x = Eval R q t y := by
  classical
  let fill := fun (r : Lists X k) (i : I) => if i ∈ s then r i else fun _ => x i
  have extend (r : Lists X k) (h : ∀ i ∈ s, Valid L R i (r i)) (i : I) :
      Valid L R i (fill r i) := by
    by_cases g : i ∈ s
    · simpa [fill,g] using h i g
    · simpa [fill,g] using constant_valid (k := k) (by omega) R L i (x i)
  calc
    _ = Eval R (fill p) s y := eval_restrict R s (fun i h => by simp [fill,h]) fixed
    _ = Eval R (fill q) s y := congrFun (profile_independent big (extend p hp) (extend q hq)
        s nd (fun i h => by simpa [fill,h] using eq i h)) y
    _ = Eval R (fill q) t y := congrFun (order_independent big (extend q hq) perm nd) y
    _ = _ := eval_restrict R t (fun i h => by simp [fill,perm.mem_iff.mpr h]) (fun _ _ => rfl)

end SparseFO
