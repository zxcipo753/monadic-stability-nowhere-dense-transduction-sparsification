module
public import SparseFO.Representatives

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable [∀ k, Countable (L k)] (A : ∀ o, StructureOn L (X o)) (j : ℕ → PoolJob)
    {u : I → Bare (PoolLang L) Unit} (c : ∀ i, TagCode (WholePool A j) (u i))
    [Finite I] {d : Bare L (TagSlots c)} {r : Bare L (TagSlots c ⊕ TagSlots c)}

def PoolRel (d : Bare L (TagSlots c)) (r : Bare L (TagSlots c ⊕ TagSlots c)) (o : Ω)
    (v w : I → UniverseAt (X o)) :=
  ∃ a b, ReadsTags c o a v ∧ ReadsTags c o b w ∧ Interp (A o) d a ∧
    Interp (A o) d b ∧ Interp (A o) r (Sum.elim a b)

theorem pool_rel_test (d : Bare L (TagSlots c)) (r : Bare L (TagSlots c ⊕ TagSlots c)) :
    FamilyTest (WholePool A j)
      (fun o (v : I ⊕ I → _) => PoolRel A j c d r o (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
  let b := WholePool A j
  let v : I ⊕ I → Bare (PoolLang L) Unit := Sum.elim u u
  let e : ∀ i, TagCode b (v i) := fun i => by cases i with
    | inl i => exact c i
    | inr i => exact c i
  let l : TagSlots c → TagSlots e := fun t => ⟨.inl t.1,t.2⟩
  let h : TagSlots c → TagSlots e := fun t => ⟨.inr t.1,t.2⟩
  let p : Bare L (TagSlots e) := .conj (.subst id l d)
    (.conj (.subst id h d) (.subst id (Sum.elim l h) r))
  apply ft_congr (read_up A j e p)
  intro o w
  constructor
  · rintro ⟨z,g,a1,a2,t⟩
    refine ⟨z ∘ l,z ∘ h,fun i => g (.inl i),fun i => g (.inr i),a1,a2,?_⟩
    rw [show Sum.elim (z ∘ l) (z ∘ h) = z ∘ Sum.elim l h by funext i; cases i <;> rfl]
    exact t
  rintro ⟨a,b,h1,h2,t1,t2,q⟩
  let z : TagSlots e → X o := fun ⟨i,k⟩ => by
    cases i with
    | inl i => exact a ⟨i,k⟩
    | inr i => exact b ⟨i,k⟩
  refine ⟨z,?_,t1,t2,?_⟩
  · rintro (i|i)
    · exact h1 i
    exact h2 i
  rw [show Sum.elim a b = z ∘ Sum.elim l h by funext i; cases i <;> rfl] at q
  exact q

omit [Finite I] in
theorem pool_rel_value (s : QuotientLaw (SpecOf c) A d r)
    {o a b v w} (e : ReadsTags c o a v) (f : ReadsTags c o b w)
    (ha : Interp (A o) d a) (hb : Interp (A o) d b) :
    PoolRel A j c d r o v w ↔ Interp (A o) r (Sum.elim a b) := by
  refine ⟨?_,fun t => ⟨_,_,e,f,ha,hb,t⟩⟩
  rintro ⟨x,y,h1,h2,hx,hy,t⟩
  have l : EqualBy (SpecOf c) A r o a x :=
    s.respects _ _ _ ha hx ((picks_eq c e h1).mpr rfl)
  have z : EqualBy (SpecOf c) A r o y b :=
    s.respects _ _ _ hy hb ((picks_eq c h2 f).mpr rfl)
  let R := fun a b : {v // Interp (A o) d v} => EqualBy (SpecOf c) A r o a.val b.val
  have trans (a b t) : R a b → R b t → R a t := fun h g => (s.equiv o).trans h g
  exact trans ⟨a,ha⟩ ⟨x,hx⟩ ⟨b,hb⟩ l (trans ⟨x,hx⟩ ⟨y,hy⟩ ⟨b,hb⟩ t z)

theorem pool_kernel (s : QuotientLaw (SpecOf c) A d r) :
    ∃ q : Bare (PoolLang L) (I ⊕ I),
      (∀ o, Equivalence (fun v w => Interp (WholePool A j o) q (Sum.elim v w))) ∧
      ∀ o a b v w, ReadsTags c o a v → ReadsTags c o b w → Interp (A o) d a →
        Interp (A o) d b → (Interp (WholePool A j o) q (Sum.elim v w) ↔ Interp (A o) r (Sum.elim a b)) := by
  let R := PoolRel A j c d r
  have e := pool_rel_test A j c d r
  have h := ft_pre e (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl : I ⊕ I → I ⊕ (I ⊕ I))
  have g := ft_pre e (Sum.elim (Sum.inr ∘ Sum.inr) Sum.inl : I ⊕ I → I ⊕ (I ⊕ I))
  obtain ⟨q,t⟩ := ft_not (ft_ex (ft_not
    (ft_and (ft_or (ft_not h) g) (ft_or (ft_not g) h))))
  have test (o v w) : Interp (WholePool A j o) q (Sum.elim v w) ↔ R o v = R o w := by
    rw [t,funext_iff]
    change (¬ ∃ u, ¬ ((¬ R o v u ∨ R o w u) ∧ (¬ R o w u ∨ R o v u))) ↔ _
    simp only [not_exists,not_not,eq_iff_iff]
    exact forall_congr' fun _ => by tauto
  refine ⟨q,fun o => ?_,?_⟩
  · simp only [test]
    exact ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  intro o a b v w e f ha hb
  rw [test]
  have ev := pool_rel_value A j c s e f ha hb
  constructor
  · intro he
    apply ev.mp
    change R o v w
    rw [he]
    exact (pool_rel_value A j c s f f hb hb).mpr ((s.equiv o).refl ⟨b,hb⟩)
  intro he
  let T := fun a b : {v // Interp (A o) d v} => EqualBy (SpecOf c) A r o a.val b.val
  have eq : T ⟨a,ha⟩ ⟨b,hb⟩ := he
  funext z
  apply propext
  constructor
  · rintro ⟨x,y,h1,h2,hx,hy,q⟩
    have val : T ⟨a,ha⟩ ⟨y,hy⟩ :=
      (pool_rel_value A j c s e h2 ha hy).mp ⟨x,y,h1,h2,hx,hy,q⟩
    exact ⟨_,_,f,h2,hb,hy,(s.equiv o).trans ((s.equiv o).symm eq) val⟩
  rintro ⟨x,y,h1,h2,hx,hy,q⟩
  have val : T ⟨b,hb⟩ ⟨y,hy⟩ :=
    (pool_rel_value A j c s f h2 hb hy).mp ⟨x,y,h1,h2,hx,hy,q⟩
  exact ⟨_,_,e,h2,ha,hy,(s.equiv o).trans eq val⟩

end
end SparseFO
