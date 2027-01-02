module
public import SparseFO.PoolClosure
public import SparseFO.ListSubstitution

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J W : Type}
    {D : ∀ o, StructureOn L (X o)} {E : StructureOn L W}

def PoolTheory (D : ∀ o, StructureOn L (X o)) : Structures L :=
  fun W E => Nonempty W ∧ ∀ p : Bare L Empty, (∀ o, Interp (D o) p Empty.elim) →
    Interp E p Empty.elim

theorem theory_closed (D : ∀ o, StructureOn L (X o)) : LimitClosed (PoolTheory D) := by
  intro A Y ne F mem u
  refine ⟨⟨LiftPoint u (fun _ => Classical.ofNonempty)⟩,?_⟩
  intro p h
  have e : EmbedTuple (W := Y) u (I := Empty) (fun _ => Empty.elim) = Empty.elim :=
    funext fun i => i.elim
  rw [← e]
  exact (interp_limit u p _).mpr (Eventually.of_forall fun i => (mem i).2 p h)

theorem theory_contains (D : ∀ o, StructureOn L (X o)) (o : Ω) [Nonempty (X o)] :
    PoolTheory D _ (D o) := ⟨inferInstance,fun _ h => h o⟩

theorem theory_low [∀ o, Nonempty (X o)] (h : SingletonBounds (RealFamily D)) :
    SingletonBounds (PoolTheory D) := by
  obtain ⟨b,t⟩ := stable_envelope h
  intro P _ p
  obtain ⟨n,m⟩ := gamma_bounds b P p
  refine ⟨n,fun W E e => m W E ?_⟩
  let _ := e.1
  exact queries_gamma b fun q => e.2 _ fun o =>
    gamma_forbids (t _ _ inferInstance (family_mem D o)) q

theorem pool_every [Finite I] (h : PoolTheory D W E) (p : Bare L I)
    (t : ∀ o v, Interp (D o) p v) (v) : Interp E p v :=
  (q_every E p).mp (h.2 _ fun o => (q_every _ _).mpr (t o)) v

def ImageLaw (E : StructureOn L W) (p : Bare L I) (r : Bare L (I ⊕ I)) (g : Bare L (I ⊕ Unit)) :=
  (∀ a x, RuleGraph E g a x → Interp E p a) ∧
  (∀ a, Interp E p a → ∃ x, RuleGraph E g a x) ∧
  ∀ a b x y, RuleGraph E g a x → RuleGraph E g b y → (x = y ↔ Interp E r (Sum.elim a b))

theorem theory_image [Finite I] (h : PoolTheory D W E) {p : Bare L I} {r : Bare L (I ⊕ I)}
    {g : Bare L (I ⊕ Unit)} (ok : ∀ o, ImageLaw (D o) p r g) : ImageLaw E p r g := by
  refine ⟨?_,?_,?_⟩
  · intro a x e
    let q := RealFO.subst id Sum.inl p (W := I ⊕ Unit)
    have t (o) (v) : Interp (D o) (QImp g q) v := by
      apply (q_imp _ _ _ _).mpr
      intro t
      apply (ok o).1 (v ∘ Sum.inl) (v (.inr ()))
      rwa [RuleGraph,show Sum.elim (v ∘ Sum.inl) (Point (v (.inr ()))) = v by
        funext j; cases j <;> rfl]
    exact (q_imp E g q (Sum.elim a (Point x))).mp (pool_every h _ t (Sum.elim a (Point x))) e
  · let q := RealFO.ex (I := Unit) (.subst id Sum.swap g)
    have test {Z} (F : StructureOn L Z) v :
        Interp F q v ↔ ∃ x, RuleGraph F g v x := by
      have t (w : Unit → Z) : Sum.elim w v ∘ Sum.swap = Sum.elim v (Point (w ())) := by
        funext i; cases i <;> rfl
      simp only [q,Interp,RealSat,t,comp_id,RuleGraph]
      exact ⟨fun ⟨u,e⟩ => ⟨_,e⟩,fun ⟨x,e⟩ => ⟨Point x,e⟩⟩
    have t (o) (v) : Interp (D o) (QImp p q) v :=
      (q_imp _ _ _ _).mpr fun g => (test _ _).mpr ((ok o).2.1 v g)
    exact fun a z => (test _ _).mp ((q_imp _ _ _ _).mp (pool_every h _ t a) z)
  let V := (I ⊕ Unit) ⊕ (I ⊕ Unit)
  let q : Bare L V := QImp (.conj (.subst id Sum.inl g) (.subst id Sum.inr g))
    (QIff (.eq (.inl (.inr ())) (.inr (.inr ()))) (.subst id (Sum.map Sum.inl Sum.inl) r))
  have t (o) (v : V → X o) : Interp (D o) q v := by
    apply (q_imp _ _ _ _).mpr
    intro e
    apply (q_iff _ _ _ _).mpr
    have graph (f : I ⊕ Unit → V) (t : Interp (D o) g (v ∘ f)) :
        RuleGraph (D o) g (v ∘ f ∘ Sum.inl) (v (f (.inr ()))) := by
      rwa [RuleGraph,show Sum.elim (v ∘ f ∘ Sum.inl) (Point (v (f (.inr ())))) = v ∘ f by
        funext j; cases j <;> rfl]
    have law := (ok o).2.2 _ _ _ _ (graph Sum.inl e.1) (graph Sum.inr e.2)
    rw [show Sum.elim (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inl) =
      v ∘ Sum.map Sum.inl Sum.inl by funext i; cases i <;> rfl] at law
    exact law
  intro a b x y u w
  let v := Sum.elim (Sum.elim a (Point x)) (Sum.elim b (Point y))
  have z := (q_iff _ _ _ _).mp ((q_imp _ _ _ _).mp (pool_every h _ t v) ⟨u,w⟩)
  change x = y ↔ Interp E r (v ∘ Sum.map Sum.inl Sum.inl) at z
  rwa [show v ∘ Sum.map Sum.inl Sum.inl = Sum.elim a b by funext i; cases i <;> rfl] at z

end
end SparseFO
