module
public import SparseFO.CopyPullback

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L J R : ℕ → Type} {P Q X Y Z : Type} {c : ℕ}
  {S : CopyScheme L J P 1} {T : CopyScheme J R Q c}
  {D : StructureOn L X} {E : StructureOn J Y} {F : StructureOn R Z}
  {e : Y → Fin 1 × X} {f : Z → Fin c × Y} {M : P → Finset X} {N : Q → Finset Y}

def ThroughOne (S : CopyScheme L J P 1) (T : CopyScheme J R Q c) :
    CopyScheme L R (P ⊕ Q × Fin 1) c where
  domain i := .conj (.subst Sum.inl id (S.domain 0)) (CopyLift S (T.domain i) (fun _ => 0))
  rel n j a := CopyLift S (T.rel n j a) (fun _ => 0)

theorem one_lift (h : ReadsCopy S D M e E) {V : Type} (p : RealFO J Q V) (N : Q → Finset Y)
    (v : V → Y) :
    RealSat D (CopyLift S p (fun _ => 0)) (LiftPalette M e N) (Prod.snd ∘ e ∘ v) ↔
      RealSat E p N v := by
  have a : (fun _ : V => (0 : Fin 1)) = Prod.fst ∘ e ∘ v :=
    funext fun _ => Subsingleton.elim _ _
  rw [a]
  exact copy_lift_truth h p N v

theorem chain_reads (h : ReadsCopy S D M e E) (g : ReadsCopy T E N f F) :
    ReadsCopy (ThroughOne S T) D (LiftPalette M e N)
      (fun z => ((f z).1,(e (f z).2).2)) F := by
  have inj : Injective (Prod.snd ∘ e) :=
    fun _ _ a => h.inj (Prod.ext (Subsingleton.elim _ _) a)
  refine ⟨?_,?_,fun n r v => (one_lift h (T.rel n r (Prod.fst ∘ f ∘ v)) N
    (Prod.snd ∘ f ∘ v)).trans (g.atom n r v)⟩
  · intro i j a
    have t := congrArg Prod.snd a
    exact g.inj (Prod.ext (congrArg (fun z : Fin c × X => z.1) a) (inj t))
  intro i x
  have q (y) := (one_lift h (T.domain i) N (Point y)).trans (g.dom i y)
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨y,t⟩ := (h.dom 0 x).mp a
    have r : (e y).2 = x := congrArg Prod.snd t
    subst x
    obtain ⟨z,u⟩ := (q y).mp b
    exact ⟨z,by simp [u]⟩
  rintro ⟨z,t⟩
  have r : (e (f z).2).2 = x := congrArg Prod.snd t
  subst x
  exact ⟨(h.dom 0 _).mpr ⟨_,Prod.ext (Subsingleton.elim _ _) rfl⟩,
    (q _).mpr ⟨z,Prod.ext (congrArg (fun z : Fin c × X => z.1) t) rfl⟩⟩

theorem chain_cover {A : Structures L} {B : Structures J} {H : Structures R}
    (h : ContainsCopy S A B) (g : ContainsCopy T B H) : ContainsCopy (ThroughOne S T) A H := by
  intro Z F m
  obtain ⟨Y,E,u,N,f,r⟩ := g _ _ m
  obtain ⟨X,D,t,M,e,a⟩ := h _ _ u
  exact ⟨X,D,t,_,_,chain_reads a r⟩

end
end SparseFO

