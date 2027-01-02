module
public import SparseFO.BookEntries

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable {s : BuiltPanel D} {A : ∀ o, StructureOn L (X o)}
    {c : PanelCodes s} {P : SortBook L (IndexTag s) (PadWidth c)}

variable (h : BookFit A c P)

def AsNamed (o : Ω) (x : QNode P (A o)) : NamedPoint s (D o) :=
  ⟨(x.1,NodeAt h o x),node_tag h o x⟩

theorem named_bijection (onto : NodesOnto h) (o : Ω) : Bijective (AsNamed h o) := by
  constructor
  · intro x y e
    have u := congrArg Subtype.val e
    exact node_eq h (congrArg Prod.fst u) (congrArg Prod.snd u)
  intro z
  obtain ⟨x,t,u⟩ := onto o _ _ z.property
  exact ⟨x,Subtype.ext (Prod.ext t u)⟩

variable {U B W Y : Type} {G : Facts U B Empty W} {F : Facts U B Empty Y} {f : W → Y}

theorem facts_transport (bij : Bijective f) (one : ∀ a x, G.unary a x ↔ F.unary a (f x))
    (two : ∀ a x y, G.binary a x y ↔ F.binary a (f x) (f y))
    (p : Sentence U B Empty n) (v : Fin n → W) : Sat G p v ↔ Sat F p (f ∘ v) := by
  induction p with
  | eq => exact bij.1.eq_iff.symm
  | unary => exact one _ _
  | binary => exact two _ _ _
  | bit z => exact z.elim
  | neg _ ih => exact not_congr (ih _)
  | conj _ _ ih jh => exact and_congr (ih _) (jh _)
  | @ex n p ih =>
    have e (x : W) : f ∘ Fin.cons x v = Fin.cons (f x) (f ∘ v) := by
      funext i; cases i using Fin.cases <;> simp
    simp only [Sat,ih,e]
    exact ⟨fun ⟨x,h⟩ => ⟨_,h⟩,fun ⟨y,h⟩ => by
      obtain ⟨x,rfl⟩ := bij.2 y
      exact ⟨_,h⟩⟩

theorem edge_transport (inj : Injective f) (two : ∀ a x y, G.binary a x y ↔ F.binary a (f x) (f y))
    (no : ∀ b, ¬ RectangleOf (F.binary b) n) (b : B) : ¬ RectangleOf (G.binary b) (n+1) := by
  rintro ⟨a,c,ia,ic,e⟩
  exact no b ⟨f ∘ a ∘ Fin.castSucc,f ∘ c ∘ Fin.castSucc,inj.comp (ia.comp (Fin.castSucc_injective _)),
    inj.comp (ic.comp (Fin.castSucc_injective _)),fun _ _ => (two _ _ _).mp (e _ _)⟩

end
end SparseFO
