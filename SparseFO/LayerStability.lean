module
public import SparseFO.LayerRetraction

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L T : ℕ → Type} {W Y : Ω → Type} {I J : Type}
    {D : ∀ o, StructureOn L (W o)} {E : ∀ o, StructureOn T (Y o)}
    (F : Layer D E I)

def LayerAllowed :=
  ∃ a : SortRule T, ∀ o v, F.live o v → ByRule (E o) (LayerValue F o) a (F.put o v)

theorem layer_real (o : Ω) (w : W o) :
    ByRule (E o) (LayerValue F o) .real (F.inc o w) :=
  ⟨w,layer_diagonal F o w⟩

theorem layer_fits {k t : ℕ} (G : Layer D E (Fin k)) (h : LayerLanguage G)
    (pos : 0 < t) (sz : 2*t ≤ k+1)
    (recov : ∀ o, ∀ s : Finset (Fin k), s.card = t → ∀ a b, G.live o a → G.live o b →
      (∀ i ∈ s, a i = b i) → G.put o a = G.put o b) :
    LayerAllowed G := by
  obtain ⟨g,e⟩ := h.graph
  have graph (o) (v) (x) : RuleGraph (E o) g v x ↔ LayerGraph G o v x := e o (Sum.elim v (Point x))
  refine ⟨.many .real k t g,fun o v d => ⟨pos,sz,?_,G.inc o ∘ v,fun _ => layer_real G o _,
    (graph _ _ _).mpr ⟨_,d,rfl,rfl⟩⟩⟩
  intro s hs a b x y ha hb eq
  obtain ⟨u,hu,rfl,rfl⟩ := (graph _ _ _).mp ha
  obtain ⟨w,hw,rfl,rfl⟩ := (graph _ _ _).mp hb
  exact recov o s hs u w hu hw fun i hi => G.inj o (eq i hi)

theorem layer_pair (G : Layer D E TwoRoles) (h : LayerLanguage G)
    (s : ℕ) (ban : ∀ o, ¬ RectangleOf (fun x y => G.live o (AtTwo x y)) s) :
    LayerAllowed G := by
  obtain ⟨g,e⟩ := h.graph
  have graph (o) (v) (x) : RuleGraph (E o) g v x ↔ LayerGraph G o v x := e o (Sum.elim v (Point x))
  let d : Bare T TwoRoles := .ex (I := Unit) (.subst id Sum.swap g)
  have domain (o) (x y) : AtPair (E o) d x y ↔
      ∃ a b, G.inc o a = x ∧ G.inc o b = y ∧ G.live o (AtTwo a b) := by
    have emp : (fun _ => ∅ : Empty → Finset (Y o)) = Empty.elim := funext fun i => i.elim
    have step (w : Unit → Y o) : Sum.elim w (AtTwo x y) ∘ Sum.swap =
        Sum.elim (AtTwo x y) (Point (w ())) := by funext i; cases i <;> rfl
    unfold AtPair
    rw [emp]
    change (∃ w, Interp (E o) g (Sum.elim w (AtTwo x y) ∘ Sum.swap)) ↔ _
    simp only [step]
    constructor
    · rintro ⟨w,m⟩
      obtain ⟨v,t,r,_⟩ := (graph o _ (w ())).mp m
      refine ⟨_,_,congrFun r (.inl ()),congrFun r (.inr ()),?_⟩
      rwa [show AtTwo (v (.inl ())) (v (.inr ())) = v by funext i; cases i <;> rfl]
    rintro ⟨a,b,rfl,rfl,t⟩
    exact ⟨Point (G.put o (AtTwo a b)),(graph _ _ _).mpr
      ⟨_,t,by funext j; cases j <;> rfl,rfl⟩⟩
  refine ⟨.pair .real .real s d g,fun o v m => ⟨?_,_,_,layer_real G o (v (.inl ())),
    layer_real G o (v (.inr ())), (domain _ _ _).mpr ⟨_,_,rfl,rfl,?_⟩,?_⟩⟩
  · rintro ⟨x,y,ix,iy,w⟩
    choose a b u z e using fun i j => (domain _ _ _).mp (w i j)
    have ax : ∃ f, G.inc o ∘ f = x := (old_points G o x).mp fun i => ⟨_,u i i⟩
    have by' : ∃ f, G.inc o ∘ f = y := (old_points G o y).mp fun i => ⟨_,z i i⟩
    obtain ⟨f,rfl⟩ := ax
    obtain ⟨l,rfl⟩ := by'
    refine ban o ⟨f,l,Injective.of_comp ix,Injective.of_comp iy,fun i j => ?_⟩
    rw [← G.inj o (u i j),← G.inj o (z i j)]
    exact e i j
  · rwa [show AtTwo (v (.inl ())) (v (.inr ())) = v by funext i; cases i <;> rfl]
  intro w
  rw [graph,show AtTwo (G.inc o (v (.inl ()))) (G.inc o (v (.inr ()))) = G.inc o ∘ v by
    funext i; cases i <;> rfl]
  exact ⟨fun ⟨a,_,t,b⟩ => (show a = v from funext fun i => G.inj o (congrFun t i)) ▸ b,
    fun b => ⟨_,m,rfl,b⟩⟩

variable [Finite I] [∀ o, Nontrivial (W o)] (h : LayerLanguage F)
    (c : ∀ o, W o) (anchor : FamilyTest E (fun o v => v () = F.inc o (c o)))
    (allowed : LayerAllowed F)
include h anchor allowed

theorem layer_generated :
    ∃ (p : SortCodes L T (LayerSlot I)) (a : Bool → SortRule T),
    ∀ X B, RealFamily E X B → GeneratedSorts (RealFamily D) p a X B := by
  obtain ⟨p,t⟩ := layer_presentation F h c anchor
  obtain ⟨r,u⟩ := allowed
  refine ⟨p,fun b => if b then r else .real,?_⟩
  rintro _ _ ⟨o,e⟩
  cases e
  refine ⟨_,_,_,_,family_mem D o,t o,fun x => ?_⟩
  rcases F.cover o x with ⟨w,rfl⟩|⟨v,d,rfl⟩
  · exact ⟨false,layer_real F o w⟩
  exact ⟨true,u o v d⟩

variable [∀ n, Countable (T n)]

theorem layer_stability (low : SingletonBounds (RealFamily D)) : SingletonBounds (RealFamily E) := by
  obtain ⟨p,a,inc⟩ := layer_generated F h c anchor allowed
  apply marked_bounds
  intro X ne B mem v _
  exact sorts_history p a low X B (fun i => inc _ _ (mem i)) v

theorem layer_omission (low : MatrixLow (RealFamily D) 1 1) : MatrixLow (RealFamily E) 1 1 := by
  obtain ⟨p,a,inc⟩ := layer_generated F h c anchor allowed
  intro P _ r
  obtain ⟨k,g⟩ := generated_omission low p a P r
  exact ⟨k,fun X B m => g _ _ (inc X B m)⟩

end
end SparseFO
