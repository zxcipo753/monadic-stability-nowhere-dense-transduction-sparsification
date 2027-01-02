module
public import SparseFO.RealGuard

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable {p : Bare (PoolLang L) Unit}

structure TagCode (D : PoolData L X) (p : Bare (PoolLang L) Unit) where
  slot : Type
  [small : Finite slot]
  graph : Bare (PoolLang L) (slot ⊕ Unit)
  typed : ∀ o a x, RuleGraph (D o) graph (Sum.inl ∘ a) x → InsideTag (D o) p x
  onto : ∀ o x, InsideTag (D o) p x → ∃ a, RuleGraph (D o) graph (Sum.inl ∘ a) x
  single : ∀ o a x y, RuleGraph (D o) graph (Sum.inl ∘ a) x →
    RuleGraph (D o) graph (Sum.inl ∘ a) y → x = y

attribute [instance] TagCode.small

def ReadsTag (c : TagCode D p) (o : Ω) (a : c.slot → X o) (x) :=
  RuleGraph (D o) c.graph (Sum.inl ∘ a) x

variable {u : I → Bare (PoolLang L) Unit} (c : ∀ i, TagCode D (u i))

abbrev TagSlots := Σ i, (c i).slot

def ReadsTags (o : Ω) (a : TagSlots c → X o) (v : I → UniverseAt (X o)) :=
  ∀ i, ReadsTag (c i) o (fun j => a ⟨i,j⟩) (v i)

theorem reads_exists (o : Ω) (v) (h : ∀ i, InsideTag (D o) (u i) (v i)) :
    ∃ a, ReadsTags c o a v := by
  choose a e using fun i => (c i).onto o _ (h i)
  exact ⟨fun j => a j.1 j.2,e⟩

theorem reads_single {o : Ω} {a v w} (h : ReadsTags c o a v) (g : ReadsTags c o a w) :
    v = w := funext fun i => (c i).single _ _ _ _ (h i) (g i)

variable [Finite I]

def JoinGraph (g : Bare (PoolLang L) (I ⊕ Unit)) :
    Bare (PoolLang L) (TagSlots c ⊕ Unit) :=
  .ex (I := I) (.conj (.allOf fun i : I => .subst id
    (Sum.elim (fun j => .inr (.inl ⟨i,j⟩)) (fun _ => .inl i)) (c i).graph)
    (.subst id (Sum.map id Sum.inr) g))

theorem join_graph (g : Bare (PoolLang L) (I ⊕ Unit)) (o : Ω) a x :
    RuleGraph (D o) (JoinGraph c g) (Sum.inl ∘ a) x ↔
      ∃ v, ReadsTags c o a v ∧ RuleGraph (D o) g v x := by
  apply exists_congr
  intro v
  apply and_congr
  · unfold ReadsTags
    rw [RealSat]
    apply forall_congr'
    intro i
    have t : Sum.elim v (Sum.elim (Sum.inl ∘ a) (Point x)) ∘
        Sum.elim (fun j => .inr (.inl (⟨i,j⟩ : TagSlots c))) (fun _ : Unit => .inl i) =
        Sum.elim (Sum.inl ∘ (fun j => a ⟨i,j⟩)) (Point (v i)) := by funext j; cases j <;> rfl
    simp only [Interp, RealSat, ReadsTag, RuleGraph,comp_id,t]
  have t : Sum.elim v (Sum.elim (Sum.inl ∘ a) (Point x)) ∘
      Sum.map id Sum.inr = Sum.elim v (Point x) := by funext j; cases j <;> rfl
  simp only [Interp,RealSat,RuleGraph,comp_id,t]

def JoinedCode {d : Bare (PoolLang L) I} {r : Bare (PoolLang L) (I ⊕ I)}
    {g : Bare (PoolLang L) (I ⊕ Unit)} (law : ∀ o, ImageLaw (D o) d r g)
    (typed : ∀ o v, Interp (D o) d v → ∀ i, InsideTag (D o) (u i) (v i)) :
    TagCode D (ImageTag g) where
  slot := TagSlots c
  graph := JoinGraph c g
  typed := by
    intro o a x e
    obtain ⟨v,_,h⟩ := (join_graph _ _ _ _ _).mp e
    exact ⟨v,h⟩
  onto := by
    rintro o x ⟨v,h⟩
    obtain ⟨a,e⟩ := reads_exists c o v (typed o v ((law o).1 _ _ h))
    exact ⟨a,(join_graph _ _ _ _ _).mpr ⟨v,e,h⟩⟩
  single := by
    intro o a x y b e
    obtain ⟨v,h,t⟩ := (join_graph _ _ _ _ _).mp b
    obtain ⟨w,f,l⟩ := (join_graph _ _ _ _ _).mp e
    cases reads_single c h f
    exact ((law o).2.2 _ _ _ _ t l).mpr (((law o).2.2 _ _ _ _ t t).mp rfl)

end
end SparseFO
