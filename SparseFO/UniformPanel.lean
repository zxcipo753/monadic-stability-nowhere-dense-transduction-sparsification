module
public import SparseFO.TaggedBounds

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} {A : Bare L Unit → Prop} {X I J : Type}
  {D : StructureOn L X} {s : Panel K A} {n : ℕ}

variable [∀ n, Countable (L n)] (low : SingletonBounds K) (closed : LimitClosed K)
    (form : SortFormation K A)
include low closed form

theorem panel_request (u : Fin n → Bare L Unit) (r : Bare L (Fin n)) (pos : 0 < n)
    (tags : ∀ i, A (u i)) :
    ∀ᶠ s : Panel K A in atTop, (∀ i, ∃ j : IndexTag s, (LabelAt s.1 j).val = u i) ∧
      ∃ p : PublicText s n, ∀ X D, K X D → ∀ a : Fin n → NamedPoint s D,
        InRoles D u (ForgetName ∘ a) →
        (Sat (TaggedFacts s D) p a ↔ Interp D r (ForgetName ∘ a)) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  obtain ⟨s,c,p,h⟩ := recursive_reading low closed form u r tags
  have r1 := panel_read s (VisibleTest (PanelBook s) p)
  filter_upwards [eventually_ge_atTop s,r1] with t st ht
  obtain ⟨q,g⟩ := ht n (Fintype.equivFin (Fin n)).symm
  refine ⟨fun i => ?_,TagReader q,?_⟩
  · obtain ⟨j,e⟩ := label_at (st.1 (c i))
    exact ⟨j,congrArg Subtype.val e⟩
  intro X D m a ha
  exact (tagged_truth q a).trans ((g _ _ m _).trans ((h _ _ m).2 _ ha))

/-- A common disjoint union with a single bound on all binary tables,
independent of both input and symbol. A reply works for any representatives
of its arguments, even when distinct tags refer to the same element. -/
theorem uniform_panel [Finite J] (n : J → ℕ) (pos : ∀ j, 0 < n j)
    (u : ∀ j, Fin (n j) → Bare L Unit) (r : ∀ j, Bare L (Fin (n j)))
    (tags : ∀ j i, A (u j i)) :
    ∃ (s : Panel K A) (d : ℕ) (idx : ∀ j, Fin (n j) → IndexTag s)
      (p : ∀ j, PublicText s (n j)),
      (∀ j i, (LabelAt s.1 (idx j i)).val = u j i) ∧ ∀ X D, K X D →
        (∀ b, ¬ RectangleOf ((TaggedFacts s D).binary b) d) ∧
        (∀ j v, InRoles D (u j) v → ∃ a : Fin (n j) → NamedPoint s D,
          ForgetName ∘ a = v ∧ ∀ i, (a i).val.1 = idx j i) ∧
        ∀ j (a : Fin (n j) → NamedPoint s D), InRoles D (u j) (ForgetName ∘ a) →
          (Sat (TaggedFacts s D) (p j) a ↔ Interp D (r j) (ForgetName ∘ a)) := by
  obtain ⟨s,h⟩ := (eventually_all.mpr fun j =>
    panel_request low closed form (u j) (r j) (pos j) (tags j)).exists
  obtain ⟨d,hd⟩ := tagged_bounds s
  choose idx t using fun j => (h j).1
  choose p g using fun j => (h j).2
  refine ⟨s,d,idx,p,t,fun X D m => ⟨hd _ _ m,?_,fun j => g j _ _ m⟩⟩
  intro j v hv
  exact ⟨fun i => ⟨(idx j i,v i),show InsideTag D (LabelAt s.1 (idx j i)).val (v i) from
    by rw [t]; exact hv i⟩,rfl,fun _ => rfl⟩

end
end SparseFO

