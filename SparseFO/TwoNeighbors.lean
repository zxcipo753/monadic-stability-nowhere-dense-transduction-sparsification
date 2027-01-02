module
public import SparseFO.PrivateOrders

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} {E : X → X → Prop} {G : BaseFamily}

def MaxDegree (E : X → X → Prop) (k : ℕ) :=
  ∀ x, ∃ s : Finset X, s.card ≤ k ∧ ∀ y, E x y → y ∈ s

def PlainTable (E : X → X → Prop) (_ : Unit) := E

def Frontier (E : X → X → Prop) (A B : Finset X) :=
  B.card ≤ 2 ∧ ∀ x ∈ A, ∀ y ∉ A, E x y → y ∈ B

def Swallow (A : Finset X) (p x : X) := if x ∈ A then p else x

theorem frontier_next [Fintype X] (s : Simple E) (d : MaxDegree E 2)
    {A B : Finset X} (h : Frontier E A B) (ne : A ≠ univ) :
    ∃ z ∉ A, ∃ C, Frontier E (insert z A) C := by
  by_cases cross : ∃ x ∈ A, ∃ y ∉ A, E x y
  · obtain ⟨x,a,z,b,t⟩ := cross
    obtain ⟨C,c,g⟩ := d z
    have e : z ∈ B := h.2 _ a _ b t
    have u := g x (s.2 _ _ t)
    refine ⟨z,b,B.erase z ∪ C.erase x,le_trans (card_union_le _ _) ?_,?_⟩
    · rw [card_erase_of_mem e,card_erase_of_mem u]
      have := h.1; omega
    intro w hw y hy f
    have no := not_or.mp (mt mem_insert.mpr hy)
    rcases mem_insert.mp hw with rfl|m
    · exact mem_union_right _ (mem_erase.mpr ⟨fun e => no.2 (e.symm ▸ a),g _ f⟩)
    exact mem_union_left _ (mem_erase.mpr ⟨no.1,h.2 w m _ no.2 f⟩)
  have ex : ∃ x, x ∉ A := by
    by_contra bad
    exact ne (Finset.ext fun x => iff_of_true (not_not.mp fun h => bad ⟨x,h⟩) (mem_univ _))
  obtain ⟨z,hz⟩ := ex
  obtain ⟨C,c,t⟩ := d z
  refine ⟨z,hz,C,c,?_⟩
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl|h
  · exact t _ e
  exact (cross ⟨_,h,_,fun g => hy (mem_insert_of_mem g),e⟩).elim

theorem swallow_flat (s : Simple E) {A B : Finset X} (h : Frontier E A B) {p : X} (a : p ∈ A) :
    Nonempty (RedMap (PlainTable E) 2 (Swallow A p)) := by
  let near := fun x => if x = p then insert x B else {x,p}
  have key (x) : Swallow A p x = p ↔ x ∈ A := by
    unfold Swallow; split <;> grind
  have single (x y) (e : Swallow A p x = y) (n : y ≠ p) : x = y := by
    unfold Swallow at e; split at e <;> grind
  have flat (x y) (t : y ∉ near x) : FlatCell (PlainTable E) (Swallow A p) x y := by
    intro _ u v w z q l m b
    unfold PlainTable
    by_cases hx : x = p
    · rw [hx] at t q m
      simp only [near,↓reduceIte,mem_insert,not_or] at t
      have ev := single _ _ l t.1
      have ez := single _ _ b t.1
      have out : y ∉ A := fun g => t.1 (l.symm.trans ((key _).mpr (ev.symm ▸ g)))
      rw [ev,ez]
      exact iff_of_false (fun e => t.2 (h.2 _ ((key _).mp q) _ out e))
        (fun e => t.2 (h.2 _ ((key _).mp m) _ out e))
    have ny : y ≠ p := fun e => t (by simp [near,hx,e])
    rw [single _ _ q hx,single _ _ m hx,single _ _ l ny,single _ _ b ny]
  refine ⟨⟨near,by intro x; simp [near]; split <;> simp,?_,?_⟩⟩
  · intro x
    unfold near
    split
    · exact le_trans (card_insert_le _ _) (Nat.add_le_add_right h.1 _)
    exact le_trans (card_insert_le _ _) (by simp)
  intro x y e
  have g := flat x y e
  exact ⟨g,fun j u v w z a b c t =>
    ⟨fun p => s.2 _ _ ((g j _ _ _ _ b a t c).mp (s.2 _ _ p)),
     fun p => s.2 _ _ ((g j _ _ _ _ b a t c).mpr (s.2 _ _ p))⟩⟩

theorem swallow_all [Fintype X] (s : Simple E) (d : MaxDegree E 2)
    {A B : Finset X} (h : Frontier E A B) {p : X} (a : p ∈ A) :
    Contracts (PlainTable E) 2 (Swallow A p) := by
  suffices step : ∀ m, Fintype.card X ≤ A.card + m →
      Contracts (PlainTable E) 2 (Swallow A p) from step _ (Nat.le_add_left _ _)
  intro m
  induction m generalizing A B with
  | zero =>
    intro t
    have e := eq_univ_of_card A (le_antisymm (card_le_univ A) t)
    exact .last (by simp [Swallow,e])
  | succ m ih =>
    intro t
    by_cases e : A = univ
    · exact .last (by simp [Swallow,e])
    obtain ⟨z,u,C,v⟩ := frontier_next s d h e
    have ne : z ≠ p := fun g => u (g.symm ▸ a)
    refine .merge (swallow_flat s h a).some z p ne ⟨z,by simp [Swallow,u]⟩
      ⟨p,by simp [Swallow]⟩ ?_
    have eq : Fuse z p (Swallow A p) = Swallow (insert z A) p := by
      funext x
      by_cases w : x ∈ A
      · simp [Swallow,Fuse,w]
      simp [Swallow,Fuse,w]
    rw [eq]
    exact ih v (mem_insert_of_mem a) (by rw [card_insert_of_notMem u]; omega)

theorem two_neighbor_width [Finite X] (s : Simple E) (d : MaxDegree E 2) :
    TwinWidthLE (PlainTable E) 2 := by
  let _ := Fintype.ofFinite X
  by_cases e : Nonempty X
  · let p := e.some
    obtain ⟨B,b,t⟩ := d p
    have f : Frontier E {p} B := ⟨b,by
      intro x h y _ g
      rw [mem_singleton.mp h] at g
      exact t _ g⟩
    have eq : Swallow {p} p = id := by funext x; simp [Swallow]; exact Eq.symm
    unfold TwinWidthLE
    rw [← eq]
    exact swallow_all s d f (mem_singleton_self p)
  exact .last (fun x => (e ⟨x⟩).elim)

end
end SparseFO
