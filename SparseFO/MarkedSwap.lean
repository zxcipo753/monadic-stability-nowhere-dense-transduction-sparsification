module
public import SparseFO.TypeMaps

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {X I J : Type} {D : StructureOn L X}
    {E : StructureOn T X} {M : Set X} {x y : X} {G H : Set (X × X)}

structure UnaryExtension (D : StructureOn L X) (E : StructureOn T X) : Prop where
  old : ∀ {I : Type} {M : Set X} {R : (I → X) → Prop}, Over D M R → Over E M R
  atom : ∀ n (r : T n), Over D ∅ (E n r) ∨
    ∃ (i : Fin n) (P : X → Prop), ∀ a, E n r a ↔ P (a i)

structure SwapData (D : StructureOn L X) (E : StructureOn T X) (M : Set X) (x y : X) : Prop where
  stable : StableTests D
  el : ElementaryBase D M
  law : Splits D M
  marks : UnaryExtension D E
  sat : Saturated E
  small : M.Countable
  apart : ApartAt D M x y

def OneWay (D : StructureOn L X) (M : Set X) (x y : X) (G : Set (X × X)) :=
  {z ∈ G | ¬ ApartAt D M x z.1 ∧ ¬ ApartAt D M y z.2}

def FixedAway (D : StructureOn L X) (M : Set X) (x y : X) :=
  {z : X × X | z.1 = z.2 ∧ ApartAt D M x z.1 ∧ ApartAt D M y z.1}

def Exchange (D : StructureOn L X) (M : Set X) (x y : X) (G : Set (X × X)) :=
  (OneWay D M x y G ∪ Rev (OneWay D M x y G)) ∪ FixedAway D M x y

def MatchState (E : StructureOn T X) (M : Set X) (x y : X) (G : Set (X × X)) :=
  G.Countable ∧ TypeMap E M G ∧ (x,y) ∈ G

theorem exchange_reverse {a b : X} (h : (a,b) ∈ Exchange D M x y G) :
    (b,a) ∈ Exchange D M x y G := by
  rcases h with (h|h)|⟨e,t,u⟩
  · exact Or.inl (Or.inr (rev_test.mpr h))
  · exact Or.inl (Or.inl (rev_test.mp h))
  change a = b at e
  subst b
  exact Or.inr ⟨rfl,t,u⟩

theorem exchange_grow (sub : G ⊆ H) :
    Exchange D M x y G ⊆ Exchange D M x y H := by
  have t : OneWay D M x y G ⊆ OneWay D M x y H := fun _ h => ⟨sub h.1,h.2⟩
  exact Set.union_subset_union (Set.union_subset_union t (Set.image_mono t)) (Set.Subset.refl _)

theorem exchange_type (d : SwapData D E M x y) (h : MatchState E M x y G) :
    TypeMap D M (Exchange D M x y G) := by
  let A := OneWay D M x y G
  have f : TypeMap D M A :=
    fun a b m R hr => h.2.1 a b (fun i => (m i).1) _ (d.marks.old hr)
  have across {u v} (l : ¬ ApartAt D M x u) (r : ¬ ApartAt D M y v) :
      ApartAt D M u v :=
    (d.law.split ((d.law.split d.apart u).resolve_left l) v).resolve_left r
  have g : TypeMap D M (A ∪ Rev A) := by
    apply maps_union d.stable d.law f (type_reverse f)
    rintro z m ⟨a,b⟩ t
    obtain ⟨_,p,q⟩ := rev_test.mp t
    exact ⟨across m.2.1 q,d.law.sym (across p m.2.2)⟩
  have fixed : TypeMap D M (FixedAway D M x y) := by
    intro I _ a b m R _
    rw [show a = b from funext fun i => (m i).1]
  apply maps_union d.stable d.law g fixed
  have transfer {i j k} (l : ¬ ApartAt D M i j) (r : ApartAt D M i k) :
      ApartAt D M j k := d.law.sym ((d.law.split r j).resolve_left l)
  rintro ⟨a,b⟩ (m|m) ⟨c,e⟩ ⟨t,p,q⟩
  · change c = e at t
    subst e
    exact ⟨transfer m.2.1 p,transfer m.2.2 q⟩
  change c = e at t
  subst e
  have v := rev_test.mp m
  exact ⟨transfer v.2.2 q,transfer v.2.1 p⟩

theorem exchange_point (d : SwapData D E M x y) (h : MatchState E M x y G) (a : X) :
    ∃ H, G ⊆ H ∧ MatchState E M x y H ∧ ∃ b, (a,b) ∈ Exchange D M x y H := by
  have fo {H} (f : TypeMap E M H) : TypeMap D M H :=
    fun u v m R hr => f u v m R (d.marks.old hr)
  by_cases l : ApartAt D M x a
  · by_cases r : ApartAt D M y a
    · exact ⟨G,Set.Subset.refl _,h,a,Or.inr ⟨rfl,l,r⟩⟩
    obtain ⟨b,f⟩ := type_extension d.sat d.small (h.1.image Prod.swap) (type_reverse h.2.1) a
    let H := Rev (insert (a,b) (Rev G))
    have inc : G ⊆ H := fun z m => rev_test.mpr (Set.mem_insert_of_mem _ (rev_test.mpr m))
    have t : TypeMap E M H := type_reverse f
    have m : (b,a) ∈ H := rev_test.mpr (Set.mem_insert _ _)
    have out : ¬ ApartAt D M x b :=
      fun g => r (mapped_apart d.el (fo t) (inc h.2.2) m g)
    exact ⟨H,inc,⟨((h.1.image _).insert _).image _,t,inc h.2.2⟩,b,
      Or.inl (Or.inr (rev_test.mpr ⟨m,out,r⟩))⟩
  obtain ⟨b,f⟩ := type_extension d.sat d.small h.1 h.2.1 a
  have m : (a,b) ∈ insert (a,b) G := Set.mem_insert _ _
  have q := Set.mem_insert_of_mem (a,b) h.2.2
  have out : ¬ ApartAt D M y b := fun g => l (mapped_apart d.el (fo (type_reverse f))
    (rev_test.mpr q) (rev_test.mpr m) g)
  exact ⟨_,Set.subset_insert _ _,⟨h.1.insert _,f,q⟩,b,Or.inl (Or.inl ⟨m,l,out⟩)⟩

theorem exchange_tuple [Finite I] (d : SwapData D E M x y) (h : MatchState E M x y G)
    (a : I → X) : ∃ H, G ⊆ H ∧ MatchState E M x y H ∧
      ∃ b : I → X, ∀ i, (a i,b i) ∈ Exchange D M x y H := by
  let _ := Fintype.ofFinite I
  suffices step : ∀ S : Finset I, ∃ H, G ⊆ H ∧ MatchState E M x y H ∧
      ∃ b : I → X, ∀ i ∈ S, (a i,b i) ∈ Exchange D M x y H by
    simpa using step univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨G,Set.Subset.refl _,h,a,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨H,inc,g,b,m⟩ := ih
    obtain ⟨K,sub,k,z,t⟩ := exchange_point d g (a i)
    refine ⟨K,inc.trans sub,k,update b i z,fun j hj => ?_⟩
    by_cases e : j = i
    · simpa [e] using t
    rw [update_of_ne e]
    exact exchange_grow sub (m _ ((mem_insert.mp hj).resolve_left e))

end SparseFO
