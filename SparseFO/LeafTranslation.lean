module
public import SparseFO.EndPresentation

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
variable {X I P Q : Type} {E O : X → X → Prop}

def ParentFormula (i j : I) : RealFO OrderedLang P I :=
  .conj (OrdAtom true i j) (.neg (.ex (I := Unit) (.conj
    (OrdAtom true (.inr i) (.inl ())) (OrdAtom true (.inl ()) (.inr j)))))

theorem parent_formula (E O : X → X → Prop) (m : P → Finset X) (v : I → X) (i j : I) :
    RealSat (OrderedData E O) (ParentFormula i j) m v ↔ ParentOf O (v i) (v j) := by
  apply and_congr Iff.rfl
  apply not_congr
  exact ⟨fun ⟨a,h⟩ => ⟨a (),h⟩,fun ⟨x,h⟩ => ⟨Point x,h⟩⟩

def ReadLeaves (i j : I) : RealFO OrderedLang P I :=
  .ex (I := Bool) (.conj (ParentFormula (.inr i) (.inl false))
    (.conj (ParentFormula (.inr j) (.inl true)) (OrdAtom false (.inl false) (.inl true))))

abbrev EndReduct (E O : X → X → Prop) := OrderedData (EndMatch (E := E)) (EndOrder E O)

theorem read_leaves (s : Simple E) (o : ForestOrder O) (m : P → Finset (DirectedEnd E))
    (v : I → X) (i j : I) :
    RealSat (EndReduct E O) (ReadLeaves i j) m (Anchor E ∘ v) ↔ E (v i) (v j) := by
  rw [← end_read s o]
  simp only [ReadLeaves,EndReduct,RealSat,parent_formula,Sum.elim_inl,Sum.elim_inr,comp_apply]
  exact ⟨fun ⟨a,h⟩ => ⟨a false,a true,h⟩,fun ⟨u,w,h⟩ => ⟨EndPair u w,h⟩⟩

def LeavesFO : {P I : Type} → RealFO OrderedLang P I → RealFO OrderedLang (Unit ⊕ P) I
  | _,_,.eq i j => .eq i j
  | _,_,.atom (false,i,j) v => ReadLeaves (v i) (v j)
  | _,_,.atom (true,i,j) v => OrdAtom true (v i) (v j)
  | _,_,.mark p i => .mark (.inr p) i
  | _,_,.neg p => .neg (LeavesFO p)
  | _,_,.conj p q => .conj (LeavesFO p) (LeavesFO q)
  | _,_,@RealFO.allOf _ _ _ J _ f => .allOf fun j : J => LeavesFO (f j)
  | _,_,@RealFO.ex _ _ _ J _ p => .ex (I := J)
      (.conj (.allOf fun j : J => .mark (.inl ()) (.inl j)) (LeavesFO p))
  | _,_,.subst t g f => .subst (Sum.map id t) g (LeavesFO f)

structure TracksLeaves (E : X → X → Prop) (m : P → Finset X)
    (n : Unit ⊕ P → Finset (DirectedEnd E)) : Prop where
  old : ∀ z, z ∈ n (.inl ()) ↔ ∃ x, Anchor E x = z
  colors : ∀ p x, Anchor E x ∈ n (.inr p) ↔ x ∈ m p

theorem leaf_marks [Finite X] (E : X → X → Prop) (m : P → Finset X) :
    ∃ n, TracksLeaves E m n := by
  let _ := Fintype.ofFinite X
  have inj : Injective (Anchor E) := fun _ _ e => congrArg RootOf e
  refine ⟨Sum.elim (fun _ => univ.image (Anchor E)) (fun p => (m p).image (Anchor E)),?_,?_⟩
  · intro z; simp
  intro p x
  exact ⟨fun h => by obtain ⟨u,hu,g⟩ := mem_image.mp h; exact inj g ▸ hu,
    fun h => mem_image_of_mem _ h⟩

theorem translate_leaves (s : Simple E) (o : ForestOrder O)
    {m : P → Finset X} {n : Unit ⊕ P → Finset (DirectedEnd E)} (t : TracksLeaves E m n)
    (p : RealFO OrderedLang P I) (v : I → X) :
    RealSat (EndReduct E O) (LeavesFO p) n (Anchor E ∘ v) ↔ RealSat (OrderedData E O) p m v := by
  induction p with
  | eq i j => exact ⟨fun e => congrArg RootOf e,congrArg (Anchor E)⟩
  | atom r g =>
    rcases r with ⟨(_|_),i,j⟩
    · exact read_leaves s o n v _ _
    change EndOrder E O (Anchor E (v (g i))) (Anchor E (v (g j))) ↔ O (v (g i)) (v (g j))
    exact ⟨fun h => h.2.resolve_right fun k => k.2 rfl,fun h => ⟨rfl,.inl h⟩⟩
  | mark i j => exact t.colors _ _
  | neg _ ih => exact not_congr (ih t _)
  | conj _ _ ih jh => exact and_congr (ih t _) (jh t _)
  | allOf _ ih => exact forall_congr' fun i => ih i t _
  | @ex P I J _ f ih =>
    have eq (u : J → X) :
        Sum.elim (Anchor E ∘ u) (Anchor E ∘ v) = Anchor E ∘ Sum.elim u v := by
      funext i; cases i <;> rfl
    simp only [LeavesFO,RealSat,Sum.elim_inl,t.old]
    constructor
    · rintro ⟨u,h,p⟩
      choose w hw using h
      rw [← show Anchor E ∘ w = u from funext hw,eq] at p
      exact ⟨w,(ih t _).mp p⟩
    exact fun ⟨u,h⟩ => ⟨Anchor E ∘ u,fun j => ⟨_,rfl⟩,by rw [eq]; exact (ih t _).mpr h⟩
  | subst g f _ ih =>
    have ht : TracksLeaves E (m ∘ g) (n ∘ Sum.map id g) :=
      ⟨t.old,fun p => t.colors (g p)⟩
    exact ih ht _

end SparseFO
