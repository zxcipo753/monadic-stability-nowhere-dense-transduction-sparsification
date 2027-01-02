module
public import SparseFO.RealLogic
public import SparseFO.CodeSample
public import SparseFO.RouteSelection

@[expose] public section
open Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X P Q V I : Type} {L : ℕ → Type} {k : ℕ}

def EndPair (x y : X) (b : Bool) := if b then y else x

def ReadEdge (D : StructureOn L X) (f : RealFO L P Bool) (M : P → Finset X) (x y : X) :=
  RealSat D f M (EndPair x y)

def AnyBit [Finite I] (f : I → RealFO L P V) : RealFO L P V :=
  .neg (.allOf fun i => .neg (f i))

theorem any_bit [Finite I] (D : StructureOn L X) (M : P → Finset X) (v : V → X)
    (f : I → RealFO L P V) :
    RealSat D (AnyBit f) M v ↔ ∃ i, RealSat D (f i) M v := by
  simp [AnyBit,RealSat]

def PlusBit (f g : RealFO L P V) : RealFO L P V := .neg (.conj (.neg f) (.neg g))

theorem plus_bit (D : StructureOn L X) (M : P → Finset X) (v : V → X)
    (f g : RealFO L P V) :
    RealSat D (PlusBit f g) M v ↔ RealSat D f M v ∨ RealSat D g M v := by
  simp only [PlusBit,RealSat,← not_or,not_not]

abbrev CodeFormula (L : ℕ → Type) (P : Type) (k : ℕ) := RealFO L P (Unit ⊕ Fin k)

def IsCode (D : StructureOn L X) (φ : CodeFormula L P k) (M : P → Finset X)
    (y : X) (v : Fin k → X) := RealSat D φ M (Sum.elim (fun _ => y) v)

abbrev EdgePalette (P : Type) (k : ℕ) := P ⊕ (Fin k ⊕ (Unit ⊕ (Fin k × Fin k)))

def FlagMarks (M : P → Finset X) (U : Fin k → Finset X) (C : Finset X)
    (f : X → Fin k → X) (F : X → X → Prop) : EdgePalette P k → Finset X :=
  Sum.elim M (Sum.elim U (Sum.elim (fun _ => C)
    (fun p => C.filter fun y => F (f y p.1) (f y p.2))))

def EdgeBody (φ : CodeFormula L P k) : RealFO L (EdgePalette P k) ((Unit ⊕ Fin k) ⊕ Bool) :=
  .conj (.mark (.inr (.inr (.inl ()))) (.inl (.inl ())))
  (.conj (.subst Sum.inl Sum.inl φ)
    (.conj (.allOf fun i : Fin k => .mark (.inr (.inl i)) (.inl (.inr i)))
      (AnyBit fun p : Fin k × Fin k =>
        .conj (.mark (.inr (.inr (.inr p))) (.inl (.inl ())))
          (.conj (.eq (.inl (.inr p.1)) (.inr false)) (.eq (.inl (.inr p.2)) (.inr true))))))

def CodeEdge (φ : CodeFormula L P k) : RealFO L (EdgePalette P k) Bool :=
  .ex (EdgeBody φ)

theorem edge_body (D : StructureOn L X) (φ : CodeFormula L P k)
    (M : P → Finset X) (U : Fin k → Finset X) (C : Finset X)
    (f : X → Fin k → X) (F : X → X → Prop) (x z : X) (w : Unit ⊕ Fin k → X) :
    RealSat D (EdgeBody φ) (FlagMarks M U C f F) (Sum.elim w (EndPair x z)) ↔
      w (.inl ()) ∈ C ∧ IsCode D φ M (w (.inl ())) (w ∘ Sum.inr) ∧
      (∀ i, w (.inr i) ∈ U i) ∧
      ∃ p : Fin k × Fin k, (w (.inl ()) ∈ C ∧ F (f (w (.inl ())) p.1) (f (w (.inl ())) p.2)) ∧
        w (.inr p.1) = x ∧ w (.inr p.2) = z := by
  have eq : Sum.elim (fun _ : Unit => w (.inl ())) (w ∘ Sum.inr) = w := by
    funext i
    cases i <;> rfl
  simp only [EdgeBody,RealSat,any_bit,FlagMarks,Sum.elim_inl,Sum.elim_inr,IsCode,
    EndPair,eq,mem_filter]
  rfl

theorem code_edge (D : StructureOn L X) (φ : CodeFormula L P k)
    (M : P → Finset X) {U : Fin k → Finset X} {C : Finset X}
    {f : X → Fin k → X} (one : SoleCode (IsCode D φ M) U C f)
    (F : X → X → Prop) (sub : ∀ x z, F x z → Cooccurs C f x z) :
    ReadEdge D (CodeEdge φ) (FlagMarks M U C f F) = F := by
  funext x z
  apply propext
  simp only [ReadEdge,CodeEdge,RealSat,edge_body]
  constructor
  · rintro ⟨w,m,c,a,p,⟨_,b⟩,u,v⟩
    have eq := (one _ m (w ∘ Sum.inr)).mp ⟨c,a⟩
    rw [← eq] at b
    exact (show F x z by simpa only [Function.comp_apply,u,v] using b)
  intro hit
  obtain ⟨_,y,m,i,j,a,b⟩ := sub x z hit
  obtain ⟨c,q⟩ := (one y m _).mpr rfl
  exact ⟨Sum.elim (fun _ => y) (f y),m,c,q,(i,j),⟨m,by simpa only [Sum.elim_inl,a,b] using hit⟩,a,b⟩

def TravelFormula (f : RealFO L P Bool) : ℕ → RealFO L (Unit ⊕ P) Bool
  | 0 => .neg (.eq false false)
  | n+1 => PlusBit (.subst Sum.inr id f)
    (.ex (I := Unit) (.conj (.subst id (EndPair (.inr false) (.inl ())) (TravelFormula f n))
      (.conj (.neg (.mark (.inl ()) (.inl ())))
        (.subst Sum.inr (EndPair (.inl ()) (.inr true)) f))))

def StopMarks (U : Finset X) (M : P → Finset X) : Unit ⊕ P → Finset X :=
  Sum.elim (fun _ => U) M

theorem travel_formula (D : StructureOn L X) (f : RealFO L P Bool)
    (U : Finset X) (M : P → Finset X) (n : ℕ) (x y : X) :
    ReadEdge D (TravelFormula f n) (StopMarks U M) x y ↔ Travel (ReadEdge D f M) U x n y := by
  induction n generalizing y with
  | zero => simp [ReadEdge,TravelFormula,RealSat,Travel]
  | succ n ih =>
    have first (w : Unit → X) :
        Sum.elim w (EndPair x y) ∘ EndPair (.inr false) (.inl ()) = EndPair x (w ()) := by
      funext b; cases b <;> rfl
    have second (w : Unit → X) :
        Sum.elim w (EndPair x y) ∘ EndPair (.inl ()) (.inr true) = EndPair (w ()) y := by
      funext b; cases b <;> rfl
    unfold ReadEdge at ih ⊢
    rw [TravelFormula,plus_bit,Travel]
    simp only [RealSat,first,second,Function.comp_id,ih]
    exact or_congr Iff.rfl ⟨fun ⟨w,a⟩ => ⟨w (),a⟩,fun ⟨z,a⟩ => ⟨fun _ => z,a⟩⟩

def SymTravel (f : RealFO L P Bool) (n : ℕ) : RealFO L (Unit ⊕ P) Bool :=
  PlusBit (TravelFormula f n) (.subst id Bool.not (TravelFormula f n))

theorem sym_travel (D : StructureOn L X) (f : RealFO L P Bool)
    (U : Finset X) (M : P → Finset X) (n : ℕ) (x y : X) :
    ReadEdge D (SymTravel f n) (StopMarks U M) x y ↔
      Travel (ReadEdge D f M) U x n y ∨ Travel (ReadEdge D f M) U y n x := by
  have flip : EndPair x y ∘ Bool.not = EndPair y x := by funext b; cases b <;> rfl
  unfold ReadEdge
  rw [SymTravel,plus_bit,RealSat,Function.comp_id,flip]
  exact or_congr (travel_formula _ _ _ _ _ _ _) (travel_formula _ _ _ _ _ _ _)

end
end SparseFO
