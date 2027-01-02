module
public import SparseFO.Localization
public import SparseFO.RecursiveSizes

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
variable {X : Type} {E : X → X → Prop} {P : X → Prop} {D : Finset X} {x y : X} {r : ℕ}

/-- Distances via a deleted point refer to the intact graph on both sides. -/
theorem path_alternative (s : Simple E) (h : Within E P x r y) (D : Finset X) :
    Within E (fun v => P v ∧ v ∉ D) x r y ∨
    ∃ z : ↥D, ∃ b : Fin (r+1), Within E P x b.val z ∧ Within E P y (r-b.val) z := by
  induction r generalizing y with
  | zero =>
    obtain ⟨m,rfl⟩ := h
    by_cases g : x ∈ D
    · exact Or.inr ⟨⟨x,g⟩,0,⟨m,rfl⟩,⟨m,rfl⟩⟩
    exact Or.inl ⟨⟨m,g⟩,rfl⟩
  | succ r ih =>
    by_cases g : y ∈ D
    · refine Or.inr ⟨⟨y,g⟩,Fin.last _,h,?_⟩
      exact within_longer (r := 0) ⟨within_end h,rfl⟩ (Nat.zero_le _)
    rcases h with h|⟨m,v,h,e⟩
    · rcases ih h with a|⟨z,b,t,u⟩
      · exact Or.inl (Or.inl a)
      exact Or.inr ⟨z,b.castSucc,t,within_longer u (by simp)⟩
    rcases ih h with a|⟨z,b,t,u⟩
    · exact Or.inl (Or.inr ⟨⟨m,g⟩,v,a,e⟩)
    have back : Within E P y 1 v := Or.inr ⟨within_end h,y,⟨m,rfl⟩,s.2 _ _ e⟩
    exact Or.inr ⟨z,b.castSucc,t,path_plus back u (by simp; omega)⟩

theorem saved_distance (s : Simple E) (D : Finset X) :
    Within E P x r y ↔ Within E (fun v => P v ∧ v ∉ D) x r y ∨
    ∃ z : ↥D, ∃ b : Fin (r+1), Within E P x b.val z ∧ Within E P y (r-b.val) z := by
  refine ⟨fun h => path_alternative s h D,?_⟩
  rintro (a|⟨_,b,h,g⟩)
  · exact within_mono a (fun _ t => t.1)
  exact path_plus h (path_back s g) (by omega)

theorem live_choices (P : X → Prop) (D : Finset X) (f : X → Prop) :
    (∃ x, P x ∧ f x) ↔ (∃ x, (P x ∧ x ∉ D) ∧ f x) ∨ ∃ z : ↥D, P z ∧ f z := by
  constructor
  · rintro ⟨x,m,h⟩
    by_cases d : x ∈ D
    · exact Or.inr ⟨⟨x,d⟩,m,h⟩
    exact Or.inl ⟨x,⟨m,d⟩,h⟩
  rintro (⟨x,m,h⟩|⟨z,m,h⟩)
  · exact ⟨x,m.1,h⟩
  exact ⟨z,m,h⟩

theorem inside_path {S : Finset X} (u v : ↥S) (p : Within E (· ∈ S) u.val r v.val) :
    ClosedBall (InducedEdge E S) r u v := by
  induction r generalizing v with
  | zero => exact ⟨trivial,Subtype.ext p.2⟩
  | succ r ih =>
    rcases p with t|⟨_,z,h,e⟩
    · exact Or.inl (ih _ t)
    exact Or.inr ⟨trivial,⟨z,within_end h⟩,ih _ h,e⟩

theorem layout_covers {S : Finset X} (A : Layout E r S) (u : ↥S) :
    ∃ i : BlockId A, ∀ v, Within E (· ∈ S) u.val r v → v ∈ ClusterPiece A i := by
  let : DecidableEq (↥S) := Classical.typeDecidableEq _
  have h := (greedy_list A.order).2
  obtain ⟨a,m,all⟩ := block_cover A.cut u ((List.mem_toFinset (a := u)).mp ((congrArg (fun s => u ∈ s) h).mpr (mem_univ _)))
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
  refine ⟨i,fun v p => ?_⟩
  let y : ↥S := ⟨v,within_end p⟩
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,all y (inside_path u y p)⟩,rfl⟩

end SparseFO
