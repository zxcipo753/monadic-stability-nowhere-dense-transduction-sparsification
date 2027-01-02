module
public import SparseFO.RecipeClosure

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable [∀ k, Countable (L k)] (A : ∀ o, StructureOn L (X o)) (j : ℕ → PoolJob)

theorem recipe_panel [∀ o, Nonempty (X o)] [Finite (PositiveSymbols L)]
    (fair : FairPool j) (low : SingletonBounds (RealFamily A)) :
    ∃ (s : BuiltPanel (WholePool A j)) (i : IndexTag s), (LabelAt s.1 i).val = GroundTag L ∧
      CompleteShelf s.1 ∧ ∃ p : ∀ n, L (n+1) → PublicText s (n+1),
      ∀ n r o (a : Fin (n+1) → X o) (v : Fin (n+1) → NamedPoint s (WholePool A j o)),
        ForgetName ∘ v = Sum.inl ∘ a →
          (Sat (TaggedFacts s (WholePool A j o)) (p n r) v ↔ A o _ r a) := by
  let F := WholePool A j
  have base : ConstructedTag F (GroundTag L) := ⟨0,ground_legal A j,rfl⟩
  have t := eventually_all.mpr fun a : PositiveSymbols L =>
    panel_request (theory_low (whole_stable A j low)) (theory_closed F)
      (recipe_formation A j fair) (fun _ => GroundTag L) (GroundRel _ a.2) (Nat.succ_pos _)
      (fun _ => base)
  obtain ⟨s,h⟩ := eventually_atTop.mp (t.and (eventually_ge_atTop
    (({⟨_,base⟩},∅,∅) : BuiltPanel F)))
  obtain ⟨T,le,cl⟩ := shelf_extend s.1
  let w : BuiltPanel F := (T,s.2)
  obtain ⟨hs,b⟩ := h w ⟨le,le_rfl⟩
  obtain ⟨i,a⟩ := label_at (b.1 (mem_singleton_self _))
  choose p g using fun n r => (hs ⟨n,r⟩).2
  refine ⟨w,i,congrArg Subtype.val a,cl,p,?_⟩
  intro n r o v z hz
  have e (k) : InsideTag (F o) (GroundTag L) (ForgetName (z k)) :=
    (ground_tag A j o _).mpr ⟨_,congrFun hz k⟩
  exact (g n r _ _ (theory_contains F o) z e).trans (by rw [hz]; exact ground_rel A j o _ r v)

omit [∀ k, Countable (L k)] in
theorem earlier_index {s : BuiltPanel D} {i : IndexTag s} {l : TagName L}
    (e : EarlierTag s.1 (LabelAt s.1 i) l) :
    ∃ j : IndexTag s, (LabelAt s.1 j).val = l ∧
      RecipeLevel (LabelAt s.1 j) < RecipeLevel (LabelAt s.1 i) := by
  obtain ⟨y,h,rfl,t⟩ := e
  obtain ⟨j,u⟩ := label_at h
  exact ⟨j,by rw [u],by rw [u]; exact t⟩

end
end SparseFO
