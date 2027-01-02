module
public import SparseFO.UniformProjection

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {I A X : Type} [DecidableEq I] [Finite A]
    (P : SortBook L I A) (D : StructureOn L X)

/-- On a base of size at least two, changing just one of the tag
coordinates selects a sort. Invalid tuples revert to the real point. -/
abbrev Address (I A : Type) := Unit ⊕ (I ⊕ A)
def headPlace : Address I A := .inl ()
def addressTag (i : I) : Address I A := .inr (.inl i)
def addressArg (a : A) : Address I A := .inr (.inr a)
def payload (i : I) (a : A) : Address I A :=
  if i = P.real then headPlace else addressArg a

def selectedTag (v : Address I A → X) (i : I) :=
  i ≠ P.real ∧ v (addressTag i) ≠ v headPlace ∧
  (∀ j, j ≠ i → v (addressTag j) = v headPlace) ∧
  LiveCode P D i (v ∘ addressArg)

theorem tag_unique {v : Address I A → X} {i j : I}
    (p : selectedTag P D v i) (q : selectedTag P D v j) : i = j := by
  by_contra ne
  exact p.2.1 (q.2.2.1 i ne)

def pickTag (v : Address I A → X) : I :=
  if e : ∃ i, selectedTag P D v i then e.choose else P.real

theorem pick_address_eq (v : Address I A → X) (i : I) :
    pickTag P D v = i ↔ selectedTag P D v i ∨
      (P.real = i ∧ ¬ ∃ j, selectedTag P D v j) := by
  unfold pickTag
  split
  next e =>
    exact ⟨fun g => .inl (g ▸ e.choose_spec),fun h =>
      tag_unique P D e.choose_spec (h.resolve_right fun t => t.2 e)⟩
  next e => exact ⟨fun t => .inr ⟨t,e⟩,fun h => (h.resolve_left fun t => e ⟨i,t⟩).1⟩

theorem pick_live (v : Address I A → X) :
    LiveCode P D (pickTag P D v) (v ∘ payload P (pickTag P D v)) := by
  generalize e : pickTag P D v = i
  rcases (pick_address_eq P D v i).mp e with t|⟨rfl,_⟩
  · simpa only [comp_def,payload,t.1,↓reduceIte] using t.2.2.2
  simpa only [comp_def,payload,↓reduceIte] using real_code P D (v headPlace)

def addressNode (v : Address I A → X) := QMk P D _ _ (pick_live P D v)

theorem address_shows (v : Address I A → X) :
    PresentsNode P D (pickTag P D v) (v ∘ payload P (pickTag P D v)) (addressNode P D v) :=
  ⟨_,rfl⟩

theorem address_real (x : X) : addressNode P D (fun _ => x) = QReal P D x := by
  have e : pickTag P D (fun _ => x) = P.real :=
    (pick_address_eq _ _ _ _).mpr (.inr ⟨rfl,fun ⟨_,h⟩ => h.2.1 rfl⟩)
  unfold addressNode
  generalize_proofs h
  revert h
  rw [e]
  exact fun _ => rfl

theorem address_onto [Nontrivial X] : Surjective (addressNode P D) := by
  intro y
  by_cases t : y.1 = P.real
  · obtain ⟨x,rfl⟩ := (real_range P y).mp t
    exact ⟨_,address_real P D x⟩
  obtain ⟨x,z,ne⟩ := exists_pair_ne X
  obtain ⟨a,g⟩ := code_onto P y
  let v : Address I A → X := Sum.elim (fun _ => z)
    (Sum.elim (fun i => if i = y.1 then x else z) a)
  have mark : selectedTag P D v y.1 :=
    ⟨t,by simpa [v,addressTag,headPlace] using ne,fun j d => by simp [v,addressTag,headPlace,d],
      g.choose⟩
  have e := (pick_address_eq P D v _).mpr (.inl mark)
  have u := address_shows P D v
  rw [e,show v ∘ payload P y.1 = a by funext j; simp [payload,t,v,addressArg]] at u
  exact ⟨v,code_single P u g⟩

end
end SparseFO
