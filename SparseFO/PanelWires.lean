module
public import SparseFO.WireCovers
public import SparseFO.UniformPanel
public import SparseFO.SingleCopyChain

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} {A : Bare L Unit → Prop} {X I J : Type}
  {D : StructureOn L X} {s : Panel K A} {n : ℕ}
variable {U B : Type} {J' R : ℕ → Type} {u : Bare L Unit} {O : X → X → Prop}
  {r : ∀ n, J' n → Bare L (Fin n)} {C : TreeFamily L}

def WireQuery : {n : ℕ} → Sentence U B Empty n → RealFO (LineLang (WireLang B)) U (Fin n)
  | _,.eq i j => .eq i j
  | _,.unary u i => .mark u i
  | _,.binary b i j => .atom (.inl (.edge b)) (Fin.cases i (fun _ => j))
  | _,.bit z => z.elim
  | _,.neg f => .neg (WireQuery f)
  | _,.conj f g => .conj (WireQuery f) (WireQuery g)
  | _,.ex f => .ex (I := Unit) (.subst id (Fin.cases (.inl ()) Sum.inr) (WireQuery f))

def FactColors [Finite X] (G : Facts U B Empty X) (u : U) :=
  let _ := Fintype.ofFinite X
  univ.filter (G.unary u)

theorem wire_query [Finite X] (G : Facts U B Empty X) (O : X → X → Prop)
    (p : Sentence U B Empty n) (v : Fin n → X) :
    RealSat (LineData (WireData G.binary) O) (WireQuery p) (FactColors G) v ↔ Sat G p v := by
  induction p with
  | eq | binary => exact Iff.rfl
  | unary u i =>
    let _ := Fintype.ofFinite X
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  | bit z => exact z.elim
  | neg _ ih => exact not_congr (ih _)
  | conj _ _ ih jh => exact and_congr (ih _) (jh _)
  | @ex m p ih =>
    have t (w : Unit → X) :
        Sum.elim w v ∘ (Fin.cases (.inl ()) Sum.inr : Fin (m+1) → Unit ⊕ Fin m) =
          Fin.cons (w ()) v := by funext a; cases a using Fin.cases <;> rfl
    rw [WireQuery,RealSat,Sat]
    simp only [RealSat,comp_id,t,ih]
    exact ⟨fun ⟨w,h⟩ => ⟨_,h⟩,fun ⟨x,h⟩ => ⟨Point x,h⟩⟩

def OnNamed (i : IndexTag s) (O : X → X → Prop) (z w : NamedPoint s D) :=
  z.val.1 = i ∧ w.val.1 = i ∧ O (ForgetName z) (ForgetName w)

theorem on_named_order (i : IndexTag s) (h : ForestOrder O) :
    ForestOrder (OnNamed (D := D) i O) := by
  refine ⟨fun _ e => h.irrefl _ e.2.2,fun a b => ⟨a.1,b.2.1,h.trans a.2.2 b.2.2⟩,?_⟩
  intro x y z a b
  rcases h.chain a.2.2 b.2.2 with e|e|e
  · exact .inl ⟨a.1,b.1,e⟩
  · exact .inr (.inl (Subtype.ext (Prod.ext (a.1.trans b.1.symm) e)))
  exact .inr (.inr ⟨b.1,a.1,e⟩)

def NamedSource (C : TreeFamily L) (s : Panel K A) (i : IndexTag s) :
    WireSource (StoredEdge s) :=
  fun Y G R => ∃ X D O, C X D O ∧
    (⟨Y,G,R⟩ : Σ Z : Type, (StoredEdge s → Z → Z → Prop) × (Z → Z → Prop)) =
    ⟨NamedPoint s D,(TaggedFacts s D).binary,OnNamed i O⟩

abbrev PanelReal (D : StructureOn L X) (u : Bare L Unit) := {x // InsideTag D u x}

def RealPort (i : IndexTag s) (h : (LabelAt s.1 i).val = u) (x : PanelReal D u) :
    NamedPoint s D := ⟨(i,x.val),by unfold MemberOf; rw [h]; exact x.property⟩

def RealRelations (D : StructureOn L X) (u : Bare L Unit)
    (r : ∀ n, J' n → Bare L (Fin n)) : StructureOn J' (PanelReal D u) :=
  fun n j v => Interp D (r n j) (Subtype.val ∘ v)

def RealJoint (C : TreeFamily L) (u : Bare L Unit) (r : ∀ n, J' n → Bare L (Fin n)) :
    Structures (LineLang J') :=
  fun Y F => ∃ X D O, C X D O ∧
    (⟨Y,F⟩ : Σ Z : Type, StructureOn (LineLang J') Z) =
    ⟨PanelReal D u,LineData (RealRelations D u r) (fun x y => O x.val y.val)⟩

end
end SparseFO
