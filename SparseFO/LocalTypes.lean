module
public import SparseFO.Logic

@[expose] public section
namespace SparseFO

variable {X : Type} {n c p : ℕ}

def ClassTriples (u : X → ℕ) : Rel 3 X := fun t =>
  t 0 ≠ t 1 ∧ u (t 0) = u (t 1) ∧ u (t 1) ≠ u (t 2)

abbrev LocalData (c p n : ℕ) (T : Type) :=
  ∀ X : Type, (X → ℕ) → Marks c p X → ℕ → (Fin n → Option (Fin c × X)) → T

def Project (u : X → ℕ) (l : ℕ) (a : Fin n → Fin c × X) :=
  fun i => if u (a i).2 = l then some (a i) else none

def Aligned {T : Type} (D : LocalData c p n T)
    (u : X → ℕ) (M : Marks c p X) (a b : Fin n → Fin c × X) (e : Equiv.Perm ℕ) :=
  ∀ l, D X u M l (Project u l a) = D X u M (e l) (Project u (e l) b)

def Reads {T : Type} (D : LocalData c p n T) (f : FO 3 c p n) :=
  ∀ (X : Type) (u : X → ℕ) (M : Marks c p X) (a b : Fin n → Fin c × X) (e : Equiv.Perm ℕ),
    Aligned D u M a b e → (Holds (ClassTriples u) M f a ↔ Holds (ClassTriples u) M f b)

theorem local_atom (f : FO 3 c p n) (D : LocalData c p n Prop)
    (h : ∀ (X : Type) (u : X → ℕ) (M : Marks c p X) (a : Fin n → Fin c × X),
      Holds (ClassTriples u) M f a ↔ ∃ l, D X u M l (Project u l a)) :
    ∃ T : Type, Finite T ∧ ∃ d : LocalData c p n T, Reads d f := by
  refine ⟨Prop,inferInstance,D,?_⟩
  intro X u M a b e H
  rw [h,h]
  constructor
  · rintro ⟨l,hl⟩
    exact ⟨e l, (H l) ▸ hl⟩
  · rintro ⟨l,hl⟩
    obtain ⟨k,rfl⟩ := e.surjective l
    exact ⟨k,(H k).symm ▸ hl⟩

theorem project_cons (u : X → ℕ) (l : ℕ) (x : Fin c × X) (a : Fin n → Fin c × X) :
    Project u l (Fin.cons x a) =
      Fin.cons (if u x.2 = l then some x else none) (Project u l a) := by
  funext i
  cases i using Fin.cases <;> simp [Project]

def ExtendData {T : Type} (D : LocalData c p (n+1) T) : LocalData c p n (T × Set T) :=
  fun X u M l a => (D X u M l (Fin.cons none a),
    {v | ∃ x, u x.2 = l ∧ D X u M l (Fin.cons (some x) a) = v})

theorem local_extension {T : Type} (D : LocalData c p (n+1) T)
    {u : X → ℕ} {M : Marks c p X} {a b : Fin n → Fin c × X} {e : Equiv.Perm ℕ}
    (h : Aligned (ExtendData D) u M a b e) (x : Fin c × X) :
    ∃ y, Aligned D u M (Fin.cons x a) (Fin.cons y b) e := by
  have eq := congrArg Prod.snd (h (u x.2))
  have mem : D X u M (u x.2) (Fin.cons (some x) (Project u (u x.2) a)) ∈
      (ExtendData D X u M (u x.2) (Project u (u x.2) a)).2 := ⟨x,rfl,rfl⟩
  rw [eq] at mem
  obtain ⟨y,hy,ey⟩ := mem
  refine ⟨y,fun l => ?_⟩
  rw [project_cons,project_cons,hy]
  by_cases E : u x.2 = l
  · subst l
    simp only [↓reduceIte]
    exact ey.symm
  · simp only [E,e.injective.ne E,↓reduceIte]
    exact congrArg Prod.fst (h l)

theorem project_some {u : X → ℕ} {l : ℕ} {a : Fin n → Fin c × X} {i} {x} :
    Project u l a i = some x ↔ u (a i).2 = l ∧ a i = x := by
  unfold Project
  split <;> simp_all

/-- A finite local invariant, constructed by induction on the particular formula.
An existential step remembers both absence and all realizable local extensions. -/
theorem local_types (f : FO 3 c p n) :
    ∃ T : Type, Finite T ∧ ∃ d : LocalData c p n T, Reads d f := by
  induction f with
  | eq i j =>
    apply local_atom _ (fun _ _ _ _ a => ∃ x, a i = some x ∧ a j = some x)
    intro X u M a
    change a i = a j ↔ _
    constructor
    · exact fun h => ⟨u (a j).2,a j,by simp [Project,h],by simp [Project]⟩
    · rintro ⟨l,x,h,g⟩
      simp only [project_some] at h g
      exact h.2.trans g.2.symm
  | origin i j =>
    apply local_atom _ (fun _ _ _ _ a => ∃ x y, a i = some x ∧ a j = some y ∧ x.2 = y.2)
    intro X u M a
    change (a i).2 = (a j).2 ↔ _
    constructor
    · exact fun h => ⟨u (a j).2,a i,a j,by simp [Project,h],by simp [Project],h⟩
    · rintro ⟨l,x,y,h,g,t⟩
      simp only [project_some] at h g
      rw [h.2,g.2,t]
  | tag i t =>
    apply local_atom _ (fun _ _ _ _ a => ∃ x, a i = some x ∧ x.1 = t)
    intro X u M a
    change (a i).1 = t ↔ _
    constructor
    · exact fun h => ⟨u (a i).2,a i,by simp [Project],h⟩
    · rintro ⟨l,x,h,g⟩
      simp only [project_some] at h
      rw [h.2,g]
  | mark i t =>
    apply local_atom _ (fun _ _ M _ a => ∃ x, a i = some x ∧ M x t = true)
    intro X u M a
    change M (a i) t = true ↔ _
    constructor
    · exact fun h => ⟨u (a i).2,a i,by simp [Project],h⟩
    · rintro ⟨l,x,h,g⟩
      simp only [project_some] at h
      rw [h.2,g]
  | atom v =>
    apply local_atom _ (fun _ _ _ _ a => ∃ x y,
      a (v 0) = some x ∧ a (v 1) = some y ∧ x.2 ≠ y.2 ∧ a (v 2) = none)
    intro X u M a
    change ((a (v 0)).2 ≠ (a (v 1)).2 ∧ u (a (v 0)).2 = u (a (v 1)).2 ∧
      u (a (v 1)).2 ≠ u (a (v 2)).2) ↔ _
    constructor
    · rintro ⟨h,g,t⟩
      exact ⟨u (a (v 1)).2,a (v 0),a (v 1),by simp [Project,g],by simp [Project],h,
        by simp [Project,Ne.symm t]⟩
    · rintro ⟨l,x,y,h,g,t,r⟩
      simp only [project_some] at h g
      refine ⟨by rwa [h.2,g.2],h.1.trans g.1.symm,fun e => ?_⟩
      simp [Project,e.symm.trans g.1] at r
  | neg f ih =>
    obtain ⟨T,hT,D,hD⟩ := ih
    exact ⟨T,hT,D,fun X u M a b e h => not_congr (hD X u M a b e h)⟩
  | conj f g ih ig =>
    obtain ⟨T,hT,D,hD⟩ := ih
    obtain ⟨S,hS,F,hF⟩ := ig
    refine ⟨T × S,inferInstance,fun X u M l a => (D X u M l a,F X u M l a),?_⟩
    intro X u M a b e h
    exact and_congr (hD X u M a b e fun l => congrArg Prod.fst (h l))
      (hF X u M a b e fun l => congrArg Prod.snd (h l))
  | ex f ih =>
    obtain ⟨T,hT,D,hD⟩ := ih
    refine ⟨T × Set T,inferInstance,ExtendData D,?_⟩
    intro X u M a b e h
    rw [Holds,Holds]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,hy⟩ := local_extension D h x
      exact ⟨y,(hD _ _ _ _ _ _ hy).mp hx⟩
    · rintro ⟨x,hx⟩
      have rev : Aligned (ExtendData D) u M b a e.symm := by
        intro l
        simpa using (h (e.symm l)).symm
      obtain ⟨y,hy⟩ := local_extension D rev x
      exact ⟨y,(hD _ _ _ _ _ _ hy).mp hx⟩

end SparseFO
