module
public import SparseFO.StreamsExist
public import SparseFO.BranchLimits

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

abbrev TwoRoles := Unit ⊕ Unit
abbrev AtTwo {X : Type} (a b : X) : TwoRoles → X := Sum.elim (fun _ => a) (fun _ => b)

variable {L : ℕ → Type} {X Y P I : Type} {D : StructureOn L X} {E : StructureOn L Y}
  {a b : X} {M : Set X} {K : Structures L}

def AtPair (D : StructureOn L X) (p : RealFO L P TwoRoles) (a b : X) :=
  RealSat D p (fun _ => ∅) (AtTwo a b)

def FreeIn (K : Structures L) (D : StructureOn L X) (a b : X) :=
  ∀ (P : Type) [Finite P] (p : RealFO L P TwoRoles), AtPair D p a b →
    ∀ n : ℕ, 0 < n → ∃ (Y : Type) (E : StructureOn L Y), K Y E ∧ RectangleOf (AtPair E p) n

def FreeHere (D : StructureOn L X) (a b : X) :=
  ∀ R, PairTest D ∅ R → R a b → ∀ n, RectangleOf R n

def AllDifferent {V : Type} {n : ℕ} (v : Fin n → V) : RealFO L P V :=
  .allOf fun i : {i : Fin n × Fin n // i.1 ≠ i.2} =>
    .neg (.eq (v i.val.1) (v i.val.2))

theorem different_test {V : Type} {n : ℕ} (v : Fin n → V) (x : V → X) (m : P → Finset X) :
    RealSat D (AllDifferent v) m x ↔ Function.Injective (x ∘ v) := by
  constructor
  · intro h i j e
    exact Classical.byContradiction fun ne => h ⟨(i,j),ne⟩ e
  exact fun h i e => i.property (h e)

def HasSquare (p : RealFO L P TwoRoles) (n : ℕ) : RealFO L P TwoRoles :=
  let l : Fin n → (Fin n ⊕ Fin n) ⊕ TwoRoles := fun i => .inl (.inl i)
  let r : Fin n → (Fin n ⊕ Fin n) ⊕ TwoRoles := fun i => .inl (.inr i)
  .ex (.conj (AllDifferent l) (.conj (AllDifferent r)
    (.allOf fun i => .allOf fun j => .subst id (AtTwo (l i) (r j)) p)))

theorem square_test (p : RealFO L P TwoRoles) (n : ℕ) :
    AtPair D (HasSquare p n) a b ↔ RectangleOf (AtPair D p) n := by
  simp only [AtPair,HasSquare,RealSat,different_test]
  constructor
  · rintro ⟨v,h,g,t⟩
    refine ⟨_,_,h,g,fun i j => ?_⟩
    have e : Sum.elim v (AtTwo a b) ∘ AtTwo (.inl (.inl i)) (.inl (.inr j)) =
        AtTwo (v (.inl i)) (v (.inr j)) := by funext z; cases z <;> rfl
    exact (congrArg (RealSat D p (fun _ => ∅)) e).mp (t i j)
  rintro ⟨u,v,h,g,t⟩
  refine ⟨Sum.elim u v,h,g,fun i j => ?_⟩
  have e : Sum.elim (Sum.elim u v) (AtTwo a b) ∘ AtTwo (.inl (.inl i)) (.inl (.inr j)) =
      AtTwo (u i) (v j) := by funext z; cases z <;> rfl
  rw [e]
  exact t i j

theorem free_local (fr : FreeIn K D a b) : FreeHere D a b := by
  rintro R ⟨P,_,p,m,hm,e⟩ hit n
  have zero : m = fun _ => ∅ := by
    funext i
    exact Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => hm i hx)
  subst m
  have eq : AtPair D p = R := by funext x y; exact propext (e (AtTwo x y))
  subst R
  by_cases pos : 0 < n
  · by_contra no
    obtain ⟨Y,E,_,u,v,hi,hj,t⟩ := fr P (.conj p (.neg (HasSquare p n)))
      ⟨hit,fun g => no ((square_test p n).mp g)⟩ n pos
    let i : Fin n := ⟨0,pos⟩
    exact (t i i).2 ((square_test p n).mpr ⟨u,v,hi,hj,fun j k => (t j k).1⟩)
  exact ⟨fun i => (pos i.pos).elim,fun i => (pos i.pos).elim,
    fun i => (pos i.pos).elim,fun i => (pos i.pos).elim,fun i => (pos i.pos).elim⟩

theorem point_diffuse {x : X} {p : Ultrafilter (Unit → X)} (out : x ∉ M)
    (tr : Traces D M (fun _ : Unit => x) p) (z : X) :
    ¬ Mean p (fun u => u () = z) := by
  intro h
  obtain ⟨v,hv,g⟩ := (tr.1.and h).exists
  have hz : z ∈ M := g ▸ hv ()
  have test : Over D M (fun u : Unit → X => u () = z) :=
    ⟨Unit,inferInstance,.mark () (),fun _ => {z},by simpa using hz,
      fun u => by simp [RealSat]⟩
  have g : x = z := (tr.2 _ test).mpr h
  exact out (g.symm ▸ hz)

def SeparateAt (D : StructureOn L X) (M : Set X) (x y : X) :=
  x ∉ M ∧ y ∉ M ∧ IndependentOver D M (fun _ : Unit => x) (fun _ : Unit => y)

def SamePair (D : StructureOn L X) (a b : X) (E : StructureOn L Y) (x y : Y) :=
  ∀ (P : Type) [Finite P] (p : RealFO L P TwoRoles), AtPair D p a b ↔ AtPair E p x y

theorem separate_free {N : Set Y} {x y : Y} (mem : K X D) (eq : SamePair D a b E x y)
    (sep : SeparateAt E N x y) : FreeIn K D a b := by
  obtain ⟨hx,hy,p,q,hp,hq,t⟩ := sep
  intro P _ f hit n _
  refine ⟨X,D,mem,(square_test (a := a) (b := b) f n).mp
    ((eq _ _).mpr ((square_test f n).mpr ?_))⟩
  have test : PairTest E N (AtPair E f) := by
    refine ⟨P,inferInstance,f,fun _ => ∅,by simp,fun u => ?_⟩
    have g : u = AtTwo (u (.inl ())) (u (.inr ())) := by funext z; cases z <;> rfl
    exact iff_of_eq (congrArg (RealSat E f (fun _ => ∅)) g)
  exact product_rectangle (P := p) (Q := q) (fun u => u ()) (fun v => v ()) (AtPair E f)
    (point_diffuse hx hp) (point_diffuse hy hq) ((t _ test).mp ((eq P f).mp hit)) n

end SparseFO
