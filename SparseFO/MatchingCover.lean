module
public import SparseFO.LeafTranslation
public import SparseFO.BallTraces

@[expose] public section
open Function
open scoped Classical
namespace SparseFO

/-- Tags are finite and index copies of the input universe. Every output
relation has a formula for each list of argument tags, including the empty
list. Marks on copies can be given separate names in P. -/
structure OrderedScheme (L : ℕ → Type) (P : Type) (c : ℕ) where
  domain : Fin c → RealFO OrderedLang P Unit
  rel : ∀ n, L n → (Fin n → Fin c) → RealFO OrderedLang P (Fin n)

variable {L : ℕ → Type} {X Y P : Type} {E O : X → X → Prop} {c : ℕ}
  {K : GraphOrderClass} {H : Structures L}

def OrderedOutput (T : OrderedScheme L P c) (E O : X → X → Prop)
    (D : StructureOn L Y) :=
  ∃ (m : P → Finset X) (e : Y → Fin c × X), Injective e ∧
    (∀ i x, RealSat (OrderedData E O) (T.domain i) m (Point x) ↔ ∃ y, e y = (i,x)) ∧
    ∀ n r v, RealSat (OrderedData E O) (T.rel n r (Prod.fst ∘ e ∘ v)) m
      (Prod.snd ∘ e ∘ v) ↔ D n r v

def LeafScheme (T : OrderedScheme L P c) : OrderedScheme L (Unit ⊕ P) c where
  domain i := .conj (.mark (.inl ()) ()) (LeavesFO (T.domain i))
  rel n r a := LeavesFO (T.rel n r a)

theorem leaf_output [Finite X] {T : OrderedScheme L P c} (s : Simple E)
    (o : ForestOrder O) {D : StructureOn L Y} (h : OrderedOutput T E O D) :
    OrderedOutput (LeafScheme T) EndMatch (EndOrder E O) D := by
  obtain ⟨m,e,inj,d,t⟩ := h
  obtain ⟨n,g⟩ := leaf_marks E m
  let f := fun y => ((e y).1,Anchor E (e y).2)
  have eq (y) (i : Fin c) (x : X) : e y = (i,x) ↔ f y = (i,Anchor E x) := by
    exact ⟨fun a => by simp [f,a],fun a =>
      Prod.ext (congrArg (fun z : Fin c × DirectedEnd E => z.1) a)
        (congrArg (fun z : Fin c × DirectedEnd E => RootOf z.2) a)⟩
  refine ⟨n,f,fun y z a => inj ((eq y _ _).mpr a),?_,fun k r v =>
    (translate_leaves s o g (T.rel k r (Prod.fst ∘ e ∘ v)) (Prod.snd ∘ e ∘ v)).trans (t k r v)⟩
  intro i z
  constructor
  · rintro ⟨old,h⟩
    obtain ⟨x,rfl⟩ := (g.old z).mp old
    obtain ⟨y,hy⟩ := (d i x).mp ((translate_leaves s o g (T.domain i) (Point x)).mp h)
    exact ⟨y,(eq _ _ _).mp hy⟩
  rintro ⟨y,a⟩
  have v : Anchor E (e y).2 = z := congrArg Prod.snd a
  subst z
  exact ⟨(g.old _).mpr ⟨_,rfl⟩,(translate_leaves s o g (T.domain i) (Point (e y).2)).mpr
    ((d _ _).mpr ⟨y,(eq _ _ _).mpr a⟩)⟩

def ForgetOrder (K : GraphOrderClass) := fun X E => ∃ O, K X E O

structure OrderedHosts (K : GraphOrderClass) : Prop where
  finite : ∀ X E O, K X E O → Finite X
  simple : ∀ X E O, K X E O → Simple E
  order : ∀ X E O, K X E O → ForestOrder O
  joint : MonadicallyDependent (OrderedClass K)

def ViaOrdered (K : GraphOrderClass) (H : Structures L) :=
  ∃ (c : ℕ) (_ : 0 < c) (P : Type) (_ : Finite P) (T : OrderedScheme L P c),
    ∀ Y D, H Y D → ∃ X E O, K X E O ∧ OrderedOutput T E O D

def SparseOrderCover (H : Structures L) :=
  ∃ K, OrderedHosts K ∧ NowhereDense (ForgetOrder K) ∧ ViaOrdered K H

def MatchingOrderCover (H : Structures L) :=
  ∃ K, OrderedHosts K ∧ (∀ X E O, K X E O → IsMatchingGraph E) ∧ ViaOrdered K H

theorem via_leaves (k : OrderedHosts K) (h : ViaOrdered K H) : ViaOrdered (LeafClass K) H := by
  obtain ⟨c,pos,P,fin,T,g⟩ := h
  refine ⟨c,pos,_,inferInstance,LeafScheme T,?_⟩
  intro Y D m
  obtain ⟨X,E,O,a,b⟩ := g Y D m
  let _ := k.finite _ _ _ a
  exact ⟨_,_,_,⟨X,E,O,a,rfl⟩,leaf_output (k.simple _ _ _ a) (k.order _ _ _ a) b⟩

theorem matching_hosts (k : OrderedHosts K) (d : ℕ)
    (ban : ∀ X E O, K X E O → ¬ RectangleOf E d) :
    OrderedHosts (LeafClass K) ∧ ∀ X E O, LeafClass K X E O → IsMatchingGraph E := by
  have m : ∀ X E O, LeafClass K X E O → IsMatchingGraph E := by
    rintro X E O ⟨Y,G,R,_,eq⟩
    cases eq
    exact end_matching
  refine ⟨⟨?_,fun _ _ _ h => (m _ _ _ h).1,?_,leaves_dependent k.joint k.simple d ban⟩,m⟩
  · rintro X E O ⟨Y,G,R,h,eq⟩
    cases eq
    let _ := k.finite _ _ _ h
    infer_instance
  rintro X E O ⟨Y,G,R,h,eq⟩
  cases eq
  exact end_forest G (k.order _ _ _ h)

theorem matching_shallow (h : IsMatchingGraph E) (r : ℕ) : ¬ CliqueMinor E r 3 := by
  have step {x y S r} (t : Within E S x r y) : x = y ∨ E x y := by
    induction r generalizing y with
    | zero => exact Or.inl t.2
    | succ r ih =>
      rcases t with p|⟨_,z,w,e⟩
      · exact ih p
      rcases ih w with rfl|g
      · exact .inr e
      exact .inl (h.2 z _ _ (h.1.2 _ _ g) e)
  rintro ⟨S,a,f,dis,walk,t⟩
  have touch (i : Fin 3) (e : 0 ≠ i) : ∃ x, S i x ∧ E (a 0) x := by
    obtain ⟨x,y,hx,hy,g⟩ := t 0 i e
    rcases step (walk 0 x hx) with eq|u
    · exact ⟨_,hy,eq.symm ▸ g⟩
    have l := h.2 _ _ _ (h.1.2 _ _ u) g
    exact (e (dis _ _ _ (f 0) (l.symm ▸ hy))).elim
  obtain ⟨x,hx,p⟩ := touch 1 (by decide)
  obtain ⟨y,hy,q⟩ := touch 2 (by decide)
  exact (by decide : (1 : Fin 3) ≠ 2) (dis _ _ _ hx (h.2 _ _ _ q p ▸ hy))

theorem sparse_to_matching (h : SparseOrderCover H) : MatchingOrderCover H := by
  obtain ⟨K,k,nd,v⟩ := h
  obtain ⟨d,g⟩ := nd 1
  obtain ⟨p,t⟩ := matching_hosts k d
    (fun X E O m e => g X E ⟨O,m⟩ (rectangle_minor (k.simple X E O m) _ e))
  exact ⟨_,p,t,via_leaves k v⟩

theorem matching_to_sparse (h : MatchingOrderCover H) : SparseOrderCover H := by
  obtain ⟨K,k,t,v⟩ := h
  refine ⟨K,k,fun r => ⟨3,?_⟩,v⟩
  rintro X E ⟨O,m⟩
  exact matching_shallow (t _ _ _ m) r

theorem matching_cover_iff (H : Structures L) :
    SparseOrderCover H ↔ MatchingOrderCover H :=
  ⟨sparse_to_matching,matching_to_sparse⟩

theorem sparse_cover_stable (h : SparseOrderCover H) :
    ∃ K, OrderedHosts K ∧ SingletonBounds (GraphInputs (ForgetOrder K)) ∧ ViaOrdered K H := by
  obtain ⟨K,k,nd,v⟩ := h
  exact ⟨K,k,graph_singletons nd,v⟩

end SparseFO
