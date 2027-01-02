module
public import SparseFO.Saturation

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

structure View (L T : ℕ → Type) where
  dom : Bare L Unit
  rel : ∀ n, T n → Bare L (Fin n)

variable {L T : ℕ → Type} {X Y I J P : Type}

def Relative (V : View L T) : {P I : Type} → RealFO T P I → RealFO L P I
  | _,_,.eq i j => .eq i j
  | _,_,.atom r f => .subst Empty.elim f (V.rel _ r)
  | _,_,.mark i j => .mark i j
  | _,_,.neg p => .neg (Relative V p)
  | _,_,.conj p q => .conj (Relative V p) (Relative V q)
  | _,_,@RealFO.allOf _ _ _ J _ f => .allOf (fun i : J => Relative V (f i))
  | _,_,@RealFO.ex _ _ _ J _ p =>
    .ex (I := J) (.conj (.allOf fun j : J => .subst Empty.elim (fun _ => Sum.inl j) V.dom)
      (Relative V p))
  | _,_,.subst g f p => .subst g f (Relative V p)

structure Expansion (L T : ℕ → Type) where
  space : Type
  full : StructureOn L space
  view : View L T

variable {A B : Expansion L T}

def PublicSet (A : Expansion L T) := {x | Interp A.full A.view.dom (Point x)}
def Expressed (A : Expansion L T) (p : Bare T I) (v : I → A.space) :=
  Interp A.full (Relative A.view p) v

theorem visible_ex (A : Expansion L T) [Finite J] (p : Bare T (J ⊕ I)) (a : I → A.space) :
    Expressed A (.ex p) a ↔
    ∃ y, InBase (PublicSet A) y ∧ Expressed A p (Sum.elim y a) := by
  have emp : (Empty.elim : Empty → Finset A.space) ∘ (Empty.elim : Empty → Empty) =
      Empty.elim := funext fun k => k.elim
  simp only [Expressed,Interp,Relative,RealSat,emp]
  rfl

theorem visible_sub (A : Expansion L T) (p : Bare T I) (f : I → J) (a : J → A.space) :
    Expressed A (.subst id f p) a ↔ Expressed A p (a ∘ f) := by
  simp only [Expressed,Interp,Relative,RealSat,Function.comp_id]

def TraceGraph (A B : Expansion L T) (G : Set (A.space × B.space)) :=
  (∀ z ∈ G, z.1 ∈ PublicSet A ∧ z.2 ∈ PublicSet B) ∧
  ∀ (I : Type) [Finite I] (p : Bare T I) (a : I → A.space) (b : I → B.space),
    (∀ i, (a i,b i) ∈ G) → (Expressed A p a ↔ Expressed B p b)

def Narrow (A B : Expansion L T) (G : Set (A.space × B.space)) :=
  G.Countable ∧ TraceGraph A B G

def Rev (G : Set (X × Y)) := Prod.swap '' G

theorem rev_test {G : Set (X × Y)} {x : X} {y : Y} : (y,x) ∈ Rev G ↔ (x,y) ∈ G :=
  ⟨by rintro ⟨⟨_,_⟩,h,e⟩; cases e; exact h, fun h => ⟨_,h,rfl⟩⟩

variable {G : Set (A.space × B.space)}

theorem reverse_graph (h : Narrow A B G) : Narrow B A (Rev G) := by
  refine ⟨h.1.image _,?_,fun _ _ p a b t => (h.2.2 _ p b a (fun i => rev_test.mp (t i))).symm⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (h.2.1 z hz).symm

theorem graph_union {s : ℕ → Set (A.space × B.space)} (inc : Monotone s)
    (all : ∀ n, Narrow A B (s n)) : Narrow A B (⋃ n, s n) := by
  refine ⟨Set.countable_iUnion (fun n => (all n).1),?_,?_⟩
  · intro z h
    obtain ⟨n,t⟩ := Set.mem_iUnion.mp h
    exact (all n).2.1 z t
  intro I _ p a b h
  obtain ⟨n,g⟩ := union_bound inc (f := fun i => (a i,b i)) h
  exact (all n).2.2 _ p a b g

theorem graph_eq (h : TraceGraph A B G) {x y : A.space} {u v : B.space}
    (p : (x,u) ∈ G) (q : (y,v) ∈ G) : x = y ↔ u = v := by
  have e := h.2 _ (.eq (.inl ()) (.inr ())) (AtTwo x y) (AtTwo u v)
    (by rintro (_|_); exact p; exact q)
  simpa only [Expressed,Interp,Relative,RealSat,AtTwo,Sum.elim_inl,Sum.elim_inr] using e

noncomputable def Big (A : Expansion L T) (U : Ultrafilter ℕ) : Expansion L T :=
  ⟨PowerSpace U A.space,PowerModel A.full U,A.view⟩

def Raised (U : Ultrafilter ℕ) (G : Set (X × Y)) :=
  Prod.map (DiagonalAt U) (DiagonalAt U) '' G

theorem diag_bare [Nonempty X] (D : StructureOn L X) (U : Ultrafilter ℕ)
    (p : Bare L I) (v : I → X) :
    Interp (PowerModel D U) p (DiagonalAt U ∘ v) ↔ Interp D p v := by
  exact (power_truth U p Empty.elim (fun _ => Empty.elim) (fun k => k.elim) (fun _ => v)).trans
    (mean_const U _)

theorem raised_graph [Nonempty A.space] [Nonempty B.space] (U : Ultrafilter ℕ)
    (h : Narrow A B G) : Narrow (Big A U) (Big B U) (Raised U G) := by
  refine ⟨h.1.image _,?_,?_⟩
  · rintro _ ⟨z,t,rfl⟩
    exact ⟨(diag_bare A.full U A.view.dom (Point z.1)).mpr (h.2.1 _ t).1,
      (diag_bare B.full U B.view.dom (Point z.2)).mpr (h.2.1 _ t).2⟩
  intro I _ p a b t
  choose z hz e using t
  have ea : a = DiagonalAt U ∘ (fun i => (z i).1) := funext fun i => congrArg Prod.fst (e i).symm
  have eb : b = DiagonalAt U ∘ (fun i => (z i).2) := funext fun i => congrArg Prod.snd (e i).symm
  rw [ea,eb]
  exact (diag_bare A.full U (Relative A.view p) _).trans
    ((h.2.2 _ p _ _ hz).trans (diag_bare B.full U (Relative B.view p) _).symm)

end SparseFO
