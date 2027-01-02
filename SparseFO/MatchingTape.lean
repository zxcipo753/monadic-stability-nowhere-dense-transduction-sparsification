module
public import SparseFO.WordWidth

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

structure Tape (X B W : Type) where
  before : W → W → Prop
  edge : W → W → Prop
  opening : W → Prop
  ink : B → W → Prop
  loc : X → W

variable {X W B : Type} {F : B → X → X → Prop} {π : X → X} {d : ℕ} {A : Tape X B W}
  {o c p q : W}

def BelowPort (A : Tape X B W) (p z : W) :=
  ∃ o c, A.opening o ∧ A.edge o c ∧ A.before o p ∧
    (¬ ∃ r, A.opening r ∧ A.before o r ∧ A.before r p) ∧ A.before o z ∧ A.before z c

structure Brackets (A : Tape X B W) (p o c : W) : Prop where
  left : A.opening o
  edge : A.edge o c
  early : A.before o p
  gap : ∀ r, A.before o r → A.before r p → ¬ A.opening r ∧ ∀ x, r ≠ A.loc x

def Framed (A : Tape X B W) (p : W) := ∃ o c, Brackets A p o c

def TapeRead (A : Tape X B W) (i : B) (x y : X) :=
  ∃ p q, A.ink i p ∧ A.edge p q ∧ BelowPort A p (A.loc x) ∧ BelowPort A q (A.loc y)

def TapeSupport (A : Tape X B W) (F : B → X → X → Prop) (π : X → X) (u v : W) :=
  u = v ∨ A.edge u v ∨ ∃ x y, A.loc x = u ∧ A.loc y = v ∧ ¬ Settled F π x y

structure TapeOK (A : Tape X B W) (F : B → X → X → Prop) (π : X → X) : Prop where
  line : StrictLine A.before
  matching : IsMatchingGraph A.edge
  free : ∀ x u, ¬ A.edge (A.loc x) u
  parts : ∀ x y, A.loc x = A.loc y ↔ π x = π y
  framed : ∀ i u v, A.ink i u → A.edge u v → Framed A u ∧ Framed A v
  correct : ∀ i x y, TapeRead A i x y ↔ Settled F π x y ∧ F i x y

theorem bracket_test (l : StrictLine A.before) (m : IsMatchingGraph A.edge)
    (g : Brackets A p o c) (z : W) :
    BelowPort A p z ↔ A.before o z ∧ A.before z c := by
  constructor
  · rintro ⟨a,b,u,e,f,n,h⟩
    have eq : a = o := by
      by_contra ne
      rcases l.2.2 _ _ ne with r|r
      · exact n ⟨_,g.left,r,g.early⟩
      exact (g.gap _ r f).1 u
    subst a
    rw [m.2 _ _ _ e g.edge] at h
    exact h
  exact fun h => ⟨o,c,g.left,g.edge,g.early,fun ⟨r,a,b,w⟩ => (g.gap _ b w).1 a,h⟩

theorem free_partner (h : TapeOK A F π) (e : A.edge p q) (x : X) :
    p ≠ A.loc x ∧ q ≠ A.loc x :=
  ⟨fun g => h.free x _ (g ▸ e),fun g => h.free x _ (g ▸ h.matching.1.2 _ _ e)⟩

theorem tape_degree (h : TapeOK A F π) (b : PendingBound F π d) :
    LocalSupport (TapeSupport A F π) (d+3) := by
  intro u
  have one : ∃ s : Finset W, s.card ≤ 1 ∧ ∀ v, A.edge u v → v ∈ s := by
    by_cases e : ∃ v, A.edge u v
    · obtain ⟨v,t⟩ := e
      exact ⟨{v},by simp,fun _ g => mem_singleton.mpr (h.matching.2 _ _ _ g t)⟩
    exact ⟨∅,by simp,fun v g => (e ⟨v,g⟩).elim⟩
  obtain ⟨s,c,g⟩ := one
  by_cases live : u ∈ Set.range A.loc
  · obtain ⟨x,rfl⟩ := live
    obtain ⟨t,y,m⟩ := b (π x)
    obtain ⟨r,l,w⟩ := image_budget π A.loc t (fun i j e => (h.parts i j).mpr e)
    refine ⟨insert (A.loc x) (s ∪ r),(card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_union_le _ _).trans (by omega))),mem_insert_self _ _,?_⟩
    rintro v (rfl|e|⟨i,j,q,rfl,a⟩)
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_left _ (g _ e))
    exact mem_insert_of_mem (mem_union_right _ (w _ (m i j ((h.parts _ _).mp q) a)))
  refine ⟨insert u s,(card_insert_le _ _).trans (by omega),mem_insert_self _ _,?_⟩
  rintro v (rfl|e|⟨i,_,q,_⟩)
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (g _ e)
  exact (live ⟨i,q⟩).elim

end
end SparseFO
