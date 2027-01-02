module
public import SparseFO.PrefixFormula
public import SparseFO.IndexedEvaluation

@[expose] public section
open Function Finset
namespace SparseFO
variable {X Y : Type} {E : Y → Y → Prop} {r : ℕ}

def addIsolate (E : Y → Y → Prop) (u v : Option Y) :=
  ∃ x y, u = some x ∧ v = some y ∧ E x y

theorem isolate_simple (s : Simple E) : Simple (addIsolate E) := by
  constructor
  · rintro _ ⟨x,y,rfl,b,h⟩
    exact s.1 y (Option.some.inj b ▸ h)
  rintro _ _ ⟨x,y,rfl,rfl,h⟩
  exact ⟨y,x,rfl,rfl,s.2 _ _ h⟩

theorem isolate_walk {S : Option Y → Prop} {v : Option Y} {y : Y}
    (t : Within (addIsolate E) S v r (some y)) :
    ∃ x, v = some x ∧ Within E (S ∘ some) x r y := by
  induction r generalizing y with
  | zero =>
    obtain ⟨m,e⟩ := t; subst v
    exact ⟨y,rfl,m,rfl⟩
  | succ r ih =>
    rcases t with a|⟨m,_,b,x,z,rfl,e,h⟩
    · obtain ⟨x,u,j⟩ := ih a
      exact ⟨x,u,.inl j⟩
    obtain rfl := Option.some.inj e
    obtain ⟨w,u,j⟩ := ih b
    exact ⟨w,u,.inr ⟨m,x,j,h⟩⟩

theorem isolate_minor {n : ℕ} (big : 2 ≤ n)
    (h : CliqueMinor (addIsolate E) r n) : CliqueMinor E r n := by
  obtain ⟨S,c,cen,dis,walk,meet⟩ := h
  have a (i : Fin n) : ∃ x, c i = some x := by
    obtain ⟨j,d⟩ : ∃ j : Fin n, i ≠ j := by
      by_cases h : i.val = 0
      · exact ⟨⟨1,by omega⟩,fun t => by have := congrArg Fin.val t; simp [h] at this⟩
      exact ⟨⟨0,by omega⟩,fun t => h (congrArg Fin.val t)⟩
    obtain ⟨_,_,m,_,x,y,rfl,rfl,_⟩ := meet i j d
    obtain ⟨w,u,_⟩ := isolate_walk (walk i (some x) m)
    exact ⟨w,u⟩
  choose b e using a
  refine ⟨fun i => S i ∘ some,b,fun i => ?_,fun i j x => dis i j (some x),?_,?_⟩
  · simpa only [Function.comp_apply,e] using cen i
  · intro i x m
    obtain ⟨w,u,t⟩ := isolate_walk (walk i (some x) m)
    exact Option.some.inj (u.symm.trans (e i)) ▸ t
  intro i j d
  obtain ⟨_,_,m,h,x,y,rfl,rfl,w⟩ := meet i j d
  exact ⟨x,y,m,h,w⟩

def IsolateFamily (K : ∀ Y : Type, (Y → Y → Prop) → Prop) :
    ∀ X : Type, (X → X → Prop) → Prop :=
  fun X A => ∃ (Y : Type) (E : Y → Y → Prop), K Y E ∧
    (Sigma.mk (β := fun U : Type => U → U → Prop) X A = ⟨Option Y,addIsolate E⟩)

theorem isolate_sparse {K : ∀ Y : Type, (Y → Y → Prop) → Prop} (h : NowhereDense K) :
    NowhereDense (SubgraphFamily (IsolateFamily K)) := by
  apply subgraph_sparse
  intro r
  obtain ⟨n,b⟩ := h r
  refine ⟨max 2 n,?_⟩
  rintro X A ⟨Y,E,m,t⟩
  cases t
  exact fun g => b _ _ m (minor_order (le_max_right _ _) (isolate_minor (le_max_left _ _) g))

end SparseFO
