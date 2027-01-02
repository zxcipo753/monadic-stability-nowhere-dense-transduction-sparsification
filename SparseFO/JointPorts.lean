module
public import SparseFO.PortCopies

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I A B U T P : Type}
  [DecidableEq I] [Finite A] (F : Description L I A U B)
  (D : ∀ o, StructureOn L (Option (X o)))
  (G : ∀ o, Facts T Unit Empty (Vertex B (oldNodes F D o)))

abbrev nextPoints (o : Ω) := Option (Vertex B (oldNodes F D o))
abbrev jointModel (o : Ω) := stepModel (D o) (G o) (LocalPoint F (oldData D o))

variable (M : ∀ o, P → Finset (nextPoints F D o))
  {H : ∀ o, StructureOn QuotientLang (oldNodes F D o)}

abbrev PortInk (T P B : Type) := (T ⊕ P) × PortCopy B

def onCopies (o : Ω) : PortInk T P B → Set (oldNodes F D o)
  | (.inl t,c) => {z | ∃ y, onPort c z = some y ∧ (G o).unary t y}
  | (.inr j,c) => {z | onPort c z ∈ M o j}

theorem joint_ports (x : ∀ o, X o)
    (names : NamesBook F.book (oldData D) H) (cuts : ReadsCuts F D H)
    (edge : ∀ o, (G o).binary () = Edge (LocalFacts F (oldData D o))) :
    FiberTests (fun o => Colored (H o) (onCopies F D G M o))
      (jointModel F D G) (fun _ => onPort) := by
  let W := fun o => Colored (H o) (onCopies F D G M o)
  have lift {V : Type} {R : ∀ o, (V → oldNodes F D o) → Prop} (h : FamilyTest H R) :
      FamilyTest W R := ft_embed (fun _ => Sum.inl) (fun _ _ _ _ => Iff.rfl) h
  refine ⟨fun o => port_surj (QReal F.book (oldData D o) (x o)),
    fun c d => lift (port_same c d),?_⟩
  intro k r
  cases r with
  | old =>
    intro t
    change FamilyTest W (fun _ v => (onPort (t 0) (v (0 : Fin 1))).isSome = true)
    cases t 0 <;> simp [onPort] <;> exact ft_const W _
  | color j =>
    intro t
    exact ⟨.atom (k := 1) (.inr ((.inl j,t 0),0)) id,fun _ _ => Iff.rfl⟩
  | edge =>
    intro t
    apply ft_congr (lift (port_link names (t 0) (t 1) (0 : Fin 2) 1))
    intro o v
    simp only [jointModel,stepModel,edge]
  | cut r J _ => exact fun t => lift (port_cut cuts r J t)

variable [∀ n, Countable (L n)] [Finite I] [Finite T] [Finite P] [Finite B]
  [∀ o, Nontrivial (X o)] {K : Structures L}

theorem joint_ladders (low : SingletonBounds K) (x : ∀ o, X o)
    (mem : ∀ o, K _ (D o)) (ok : ∀ o, Interp (oldData D o) (SortCheck F) Empty.elim)
    (edge : ∀ o, (G o).binary () = Edge (LocalFacts F (oldData D o)))
    (p : BlockFO (StepSymbol L T) P 1 1) :
    ∃ n, ∀ o, ¬ Ladder (Evaluate (jointModel F D G o) p (M o)) n := by
  let _ := Fintype.ofFinite B
  obtain ⟨H,st,names,cuts⟩ := joint_book F D low x mem ok
  have h := joint_ports F D G M x names cuts edge
  apply fiber_bound h (family_low (input_colors st)
    (fun o => ⟨_,_,family_mem H o,rfl⟩)) p M
  exact fun j c => ⟨.atom (k := 1) (.inr ((.inr j,c),0)) (fun _ => ()),fun _ _ => Iff.rfl⟩

end
end SparseFO
