module
public import SparseFO.RackObstructions

@[expose] public section
open Function Finset
namespace SparseFO

variable {P Q V X : Type} {n : ℕ}

abbrev GSignature (P : Type) := ColorLang GraphLang P

def twoPlaces (x y : X) : Fin 2 → X := Fin.cases x (fun _ => y)

def gRaw (D : StructureOn (GSignature P) X) (x y : X) :=
  D 2 (.inl (0,1)) (twoPlaces x y)

def gEdge (D : StructureOn (GSignature P) X) (x y : X) :=
  x ≠ y ∧ gRaw D x y ∧ gRaw D y x

def gColor (D : StructureOn (GSignature P) X) (t : P) : Set X :=
  fun x => D 1 (.inr (t,0)) (fun _ => x)

def gModel (D : StructureOn (GSignature P) X) :=
  Colored (AdjacencyData (gEdge D)) (gColor D)

theorem g_simple (D : StructureOn (GSignature P) X) : Simple (gEdge D) :=
  ⟨fun _ h => h.1 rfl,fun _ _ h => ⟨Ne.symm h.1,h.2.2,h.2.1⟩⟩

theorem g_recover {G : X → X → Prop} (s : Simple G) (m : P → Set X) :
    gModel (Colored (AdjacencyData G) m) = Colored (AdjacencyData G) m := by
  have h : gEdge (Colored (AdjacencyData G) m) = G := by
    funext x y
    apply propext
    change (x ≠ y ∧ G x y ∧ G y x) ↔ _
    exact ⟨fun u => u.2.1,fun u => ⟨fun e => s.1 y (e ▸ u),u,s.2 x y u⟩⟩
  rw [gModel,h]
  rfl

def gAtom (v : Fin n → V) : GSignature P n → RealFO (GSignature P) Q V
  | .inl (i,j) => .conj (.neg (.eq (v i) (v j)))
      (.conj (.atom (k := 2) (.inl (0,1)) (twoPlaces (v i) (v j)))
        (.atom (k := 2) (.inl (0,1)) (twoPlaces (v j) (v i))))
  | .inr (t,i) => .atom (k := 1) (.inr (t,0)) (fun _ => v i)

def gNormalize : {Q V : Type} → RealFO (GSignature P) Q V → RealFO (GSignature P) Q V
  | _,_,.eq i j => .eq i j
  | _,_,.atom r v => gAtom v r
  | _,_,.mark i j => .mark i j
  | _,_,.neg f => .neg (gNormalize f)
  | _,_,.conj f g => .conj (gNormalize f) (gNormalize g)
  | _,_,@RealFO.allOf _ _ _ _ _ f => .allOf fun i => gNormalize (f i)
  | _,_,@RealFO.ex _ _ _ _ _ f => .ex (gNormalize f)
  | _,_,.subst g h f => .subst g h (gNormalize f)

def gWiring : {Q V : Type} → {p : RealFO (GSignature P) Q V} →
    Wiring p → Wiring (gNormalize p)
  | _,_,_,.eq => .eq
  | _,_,_,@Wiring.atom _ _ _ _ r _ => by
    rcases r with ⟨_,_⟩ | ⟨_,_⟩
    · exact .conj (.neg .eq) (.conj .atom .atom)
    exact .atom
  | _,_,_,.mark => .mark
  | _,_,_,.neg d => .neg (gWiring d)
  | _,_,_,.conj d e => .conj (gWiring d) (gWiring e)
  | _,_,_,@Wiring.allOf _ _ _ J _ _ _ d => .allOf (J := J) fun i => gWiring (d i)
  | _,_,_,@Wiring.ex _ _ _ J _ _ _ d => .ex (J := J) (gWiring d)
  | _,_,_,.subst d => .subst (gWiring d)

theorem g_normalize (D : StructureOn (GSignature P) X) (p : RealFO (GSignature P) Q V)
    (M : Q → Finset X) (v : V → X) :
    RealSat D (gNormalize p) M v ↔ RealSat (gModel D) p M v := by
  induction p with
  | eq | mark => rfl
  | @atom _ V _ r f =>
    rcases r with ⟨i,j⟩ | ⟨t,i⟩
    · have e (x y : V) : v ∘ twoPlaces x y = twoPlaces (v x) (v y) := by
        funext a
        refine Fin.cases ?_ (fun _ => ?_) a <;> rfl
      rw [gNormalize,gAtom,RealSat,RealSat,RealSat,RealSat,RealSat,RealSat,RealSat,e,e]
      rfl
    rfl
  | neg _ ih => exact not_congr (ih M v)
  | conj _ _ ih jh => exact and_congr (ih M v) (jh M v)
  | allOf _ ih => exact forall_congr' fun i => ih i M v
  | ex _ ih => exact exists_congr fun a => ih M (Sum.elim a v)
  | subst g u _ ih => exact ih (M ∘ g) (v ∘ u)

end SparseFO
