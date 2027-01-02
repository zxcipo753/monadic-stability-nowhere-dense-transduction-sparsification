module
public import SparseFO.LinearCovers
public import SparseFO.MatrixTuples

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {V X B : Type}

def GridAtom (p : Bare L TwoRoles) (i j : V) : RealFO L (Fin 3) V :=
  .subst Empty.elim (AtTwo i j) p

theorem grid_atom (D : StructureOn L X) (p : Bare L TwoRoles) (M : Fin 3 → Finset X)
    (v : V → X) (i j : V) :
    RealSat D (GridAtom p i j) M v ↔ AtPair D p (v i) (v j) := by
  have e : M ∘ (Empty.elim : Empty → Fin 3) = fun _ => ∅ := funext fun x => x.elim
  have u : v ∘ AtTwo i j = AtTwo (v i) (v j) := by funext a; cases a <;> rfl
  rw [GridAtom,RealSat,e,u]; rfl

def GridColor (D : StructureOn L X) (b : B → Bare L TwoRoles) (x y : X) :=
  fun i => AtPair D (b i) x y

def DifferentColor [Finite B] (b : B → Bare L TwoRoles) (x y z : V) : RealFO L (Fin 3) V :=
  .neg (.allOf fun i => .conj
    (.neg (.conj (GridAtom (b i) x z) (.neg (GridAtom (b i) y z))))
    (.neg (.conj (GridAtom (b i) y z) (.neg (GridAtom (b i) x z)))))

theorem different_color [Finite B] (D : StructureOn L X) (b : B → Bare L TwoRoles)
    (M : Fin 3 → Finset X) (v : V → X) (x y z : V) :
    RealSat D (DifferentColor b x y z) M v ↔
      GridColor D b (v x) (v z) ≠ GridColor D b (v y) (v z) := by
  rw [DifferentColor,RealSat,RealSat,Ne,funext_iff]
  apply not_congr
  apply forall_congr'
  intro i
  rw [RealSat,RealSat,RealSat,RealSat,RealSat,RealSat,RealSat,
    grid_atom,grid_atom]
  unfold GridColor
  exact ⟨fun ⟨a,c⟩ => propext ⟨fun t => by_contradiction fun e => a ⟨t,e⟩,
    fun t => by_contradiction fun e => c ⟨t,e⟩⟩,fun h => by rw [h]; simp⟩

def NextSecond (o : Bare L TwoRoles) (x y : V) : RealFO L (Fin 3) V :=
  .conj (GridAtom o x y) (.neg (.ex (I := Unit) (.conj (.mark 1 (.inl ()))
    (.conj (GridAtom o (.inr x) (.inl ())) (GridAtom o (.inl ()) (.inr y))))))

def Consecutive (O : X → X → Prop) (S : Finset X) (x y : X) :=
  O x y ∧ ¬ ∃ w ∈ S, O x w ∧ O w y

theorem next_second (D : StructureOn L X) (o : Bare L TwoRoles) (M : Fin 3 → Finset X)
    (v : V → X) (x y : V) :
    RealSat D (NextSecond o x y) M v ↔ Consecutive (AtPair D o) (M 1) (v x) (v y) := by
  rw [NextSecond,RealSat,grid_atom,RealSat,RealSat]
  refine and_congr Iff.rfl (not_congr ?_)
  simp only [RealSat,grid_atom,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun ⟨w,g⟩ => ⟨w (),g⟩,fun ⟨w,g⟩ => ⟨Point w,g⟩⟩

def GridProbe [Finite B] (o : Bare L TwoRoles) (b : B → Bare L TwoRoles) :
    RealFO L (Fin 3) (Bool ⊕ Bool) :=
  .ex (I := Fin 3) (.conj (.mark 0 (.inl 0)) (.conj (.mark 1 (.inl 1))
    (.conj (.mark 2 (.inl 2)) (.conj (NextSecond o (.inl 0) (.inl 1))
    (.conj (GridAtom o (.inr (.inl false)) (.inl 0))
    (.conj (GridAtom o (.inl 0) (.inr (.inl true)))
    (.conj (GridAtom o (.inr (.inr false)) (.inl 2))
    (.conj (GridAtom o (.inl 2) (.inr (.inr true)))
      (DifferentColor b (.inl 0) (.inl 1) (.inl 2))))))))))

def ReadsCell {C : Type} (O : X → X → Prop) (F : X → X → C)
    (M : Fin 3 → Finset X) (u v : Bool → X) :=
  ∃ x ∈ M 0, ∃ y ∈ M 1, ∃ z ∈ M 2, Consecutive O (M 1) x y ∧
    O (u false) x ∧ O x (u true) ∧ O (v false) z ∧ O z (v true) ∧ F x z ≠ F y z

theorem grid_probe [Finite B] (D : StructureOn L X) (o : Bare L TwoRoles) (b : B → Bare L TwoRoles)
    (M : Fin 3 → Finset X) (u v : Bool → X) :
    RealSat D (GridProbe o b) M (Sum.elim u v) ↔
    ReadsCell (AtPair D o) (GridColor D b) M u v := by
  rw [GridProbe,RealSat]
  simp only [RealSat,next_second,grid_atom,different_color,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun ⟨w,a,c,d,t⟩ => ⟨w 0,a,w 1,c,w 2,d,t⟩,
    fun ⟨x,a,y,c,z,d,t⟩ => ⟨![x,y,z],a,c,d,t⟩⟩

end
end SparseFO
