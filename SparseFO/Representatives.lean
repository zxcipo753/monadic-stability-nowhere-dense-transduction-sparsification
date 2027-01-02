module
public import SparseFO.PresentedSorts

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable {u : I → Bare (PoolLang L) Unit} (c : ∀ i, TagCode D (u i))

def SpecOf := fun i => Describes (c i)

theorem picks_exist (o : Ω) (a : TagSlots c → X o) :
    WellSorted (SpecOf c) o a ↔ ∃ v, ReadsTags c o a v := by
  exact ⟨fun h => Classical.skolem.mp h,fun ⟨_,h⟩ i => ⟨_,h i⟩⟩

theorem pick_eq {o : Ω} {a b v w} (h : ReadsTags c o a v) (t : ReadsTags c o b w) (i) :
    (SpecOf c i).same o (PickAt (SpecOf c) a i) (PickAt (SpecOf c) b i) ↔ v i = w i := by
  constructor
  · rintro ⟨x,e,f⟩
    exact ((c i).single o _ _ _ (h i) e).trans ((c i).single o _ _ _ f (t i))
  intro e
  exact ⟨_,h i,by rw [e]; exact t i⟩

theorem picks_eq {o : Ω} {a b v w} (h : ReadsTags c o a v) (t : ReadsTags c o b w) :
    SamePicks (SpecOf c) o a b ↔ v = w :=
  (forall_congr' (pick_eq c h t)).trans funext_iff.symm

variable {A : ∀ o, StructureOn L (X o)} {d : Bare L (TagSlots c)}
  {p : Bare (PoolLang L) I}

def LiftTest (A : ∀ o, StructureOn L (X o)) (d : Bare L (TagSlots c)) (p : Bare (PoolLang L) I) :=
  ∀ o v, Interp (D o) p v ↔ ∃ a, ReadsTags c o a v ∧ Interp (A o) d a

theorem test_value (s : SaturatedRoles (SpecOf c) A d) (h : LiftTest c A d p)
    {o a v} (e : ReadsTags c o a v) :
    Interp (D o) p v ↔ Interp (A o) d a := by
  rw [h]
  refine ⟨?_,fun t => ⟨_,e,t⟩⟩
  rintro ⟨b,g,t⟩
  exact s.change _ _ _ t ((picks_exist _ _ _).mpr ⟨_,e⟩) ((picks_eq c g e).mpr rfl)

theorem lift_typed (h : LiftTest c A d p) (o v) (e : Interp (D o) p v) (i) :
    InsideTag (D o) (u i) (v i) := by
  obtain ⟨_,t,_⟩ := (h _ _).mp e
  exact (c i).typed _ _ _ (t i)

variable [Finite I] {r : Bare (PoolLang L) (I ⊕ I)} {g : Bare (PoolLang L) (I ⊕ Unit)}

theorem join_spec (s : SaturatedRoles (SpecOf c) A d) (h : LiftTest c A d p)
    (law : ∀ o, ImageLaw (D o) p r g)
    (rel : ∀ o, Picks (SpecOf c) o → Picks (SpecOf c) o → Prop)
    (correct : ∀ o a b v w, ReadsTags c o a v → ReadsTags c o b w →
      Interp (A o) d a → Interp (A o) d b → (Interp (D o) r (Sum.elim v w) ↔ rel o a b)) :
    Describes (JoinedCode c law (lift_typed c h)) = BuiltSort (SpecOf c) A d rel := by
  have ex (o a) : Interp (A o) d a → ∃ v x, ReadsTags c o a v ∧ RuleGraph (D o) g v x := by
    intro e
    obtain ⟨v,t⟩ := (picks_exist _ _ _).mp (s.typed _ _ e)
    obtain ⟨x,l⟩ := (law o).2.1 v ((h _ _).mpr ⟨_,t,e⟩)
    exact ⟨v,x,t,l⟩
  have back (o a v x) (e : ReadsTags c o a v) (t : RuleGraph (D o) g v x) :=
    (test_value c s h e).mp ((law o).1 _ _ t)
  unfold Describes BuiltSort
  simp only [ReadsTag,JoinedCode,join_graph]
  congr 1
  · funext o a
    apply propext
    exact ⟨fun ⟨_,_,e,t⟩ => back _ _ _ _ e t,fun a => by
      obtain ⟨_,_,e,t⟩ := ex _ _ a
      exact ⟨_,_,e,t⟩⟩
  funext o a b
  apply propext
  constructor
  · rintro ⟨x,⟨v,e,t⟩,w,f,l⟩
    have a1 := back _ _ _ _ e t
    have a2 := back _ _ _ _ f l
    exact ⟨a1,a2,(correct _ _ _ _ _ e f a1 a2).mp (((law o).2.2 _ _ _ _ t l).mp rfl)⟩
  rintro ⟨a1,a2,k⟩
  obtain ⟨v,x,e,t⟩ := ex _ _ a1
  obtain ⟨w,y,f,l⟩ := ex _ _ a2
  cases ((law o).2.2 _ _ _ _ t l).mpr ((correct _ _ _ _ _ e f a1 a2).mpr k)
  exact ⟨_,⟨_,e,t⟩,_,f,l⟩

end
end SparseFO
