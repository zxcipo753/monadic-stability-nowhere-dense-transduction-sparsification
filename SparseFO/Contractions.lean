module
public import SparseFO.DependenceMatrices
public import SparseFO.DistantRows

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {X B : Type} {F : B → X → X → Prop} {d : ℕ} {π : X → X}

/-- Atoms can use either direction of a binary table, a unary table,
or a constant. Includes relational signatures of arity at most two. -/
def BinaryBasis (D : StructureOn L X) (F : B → X → X → Prop) :=
  ∀ n r, (∃ p, ∀ v, D n r v ↔ p) ∨ (∃ i, ∃ p : X → Prop, ∀ v, D n r v ↔ p (v i)) ∨
    ∃ i j b, ∀ v, D n r v ↔ F b (v i) (v j)

def FlatCell (F : B → X → X → Prop) (π : X → X) (a b : X) :=
  ∀ j x y z w, π x = a → π y = b → π z = a → π w = b → (F j x y ↔ F j z w)

/-- Labels of parts need not be consecutive. The budget includes the
part itself. Both directions must be constant outside the budget. -/
structure RedMap (F : B → X → X → Prop) (d : ℕ) (π : X → X) where
  near : X → Finset X
  self : ∀ a, a ∈ near a
  degree : ∀ a, (near a).card ≤ d+1
  flat : ∀ a b, b ∉ near a → FlatCell F π a b ∧ FlatCell F π b a

def Fuse (a b : X) (π : X → X) (x : X) := if π x = a then b else π x

inductive Contracts (F : B → X → X → Prop) (d : ℕ) : (X → X) → Prop where
  | last {π : X → X} (one : ∀ x y, π x = π y) : Contracts F d π
  | merge {π : X → X} (r : RedMap F d π) (a b : X) (ne : a ≠ b)
      (live : a ∈ Set.range π) (other : b ∈ Set.range π)
      (tail : Contracts F d (Fuse a b π)) : Contracts F d π

def TwinWidthLE (F : B → X → X → Prop) (d : ℕ) := Contracts F d id

def Spread (r : RedMap F d π) (s : Finset X) : ℕ → Finset X
  | 0 => s
  | n+1 => (Spread r s n).biUnion r.near

variable (r : RedMap F d π) (s : Finset X) {m n : ℕ}

theorem spread_add (m n : ℕ) : Spread r s (m+n) = Spread r (Spread r s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,Spread,ih,Spread]

theorem spread_mono (h : m ≤ n) : Spread r s m ⊆ Spread r s n := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih =>
    intro x hx
    rw [Spread]
    exact mem_biUnion.mpr ⟨x,ih hx,r.self _⟩

theorem spread_size (n : ℕ) : (Spread r s n).card ≤ s.card * (d+1)^n := by
  induction n with
  | zero => simp [Spread]
  | succ n ih =>
    rw [Spread,pow_succ,← mul_assoc]
    apply le_trans card_biUnion_le
    apply le_trans (sum_le_sum (fun a _ => r.degree a))
    simpa using Nat.mul_le_mul_right (d+1) ih

def LoadAt {I : Type} [Fintype I] (f : I → X) (π : X → X) (a : X) :=
  univ.filter fun i => π (f i) = a

theorem fuse_load {I : Type} [Fintype I] (f : I → X) (π : X → X) (a b c : X) :
    (LoadAt f (Fuse a b π) c).card ≤ (LoadAt f π a).card + (LoadAt f π c).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i h
  have hx : Fuse a b π (f i) = c := (mem_filter.mp h).2
  by_cases e : π (f i) = a
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by simpa [Fuse,e] using hx⟩)

/-- Stop at the first overloaded part, counting two samples separately.
This allows overlaps between the samples. -/
theorem first_heavy {I : Type} [Fintype I] [Nonempty I] (x y : I → X)
    (h : Contracts F d π) (k : ℕ) (enough : k < Fintype.card I)
    (small : ∀ a, (LoadAt x π a).card ≤ k ∧ (LoadAt y π a).card ≤ k) :
    ∃ (ρ : X → X) (_ : RedMap F d ρ) (a : X),
      ((LoadAt x ρ a).card > k ∨ (LoadAt y ρ a).card > k) ∧
      ∀ b, (LoadAt x ρ b).card ≤ k+k ∧ (LoadAt y ρ b).card ≤ k+k := by
  induction h with
  | @last π one =>
    let i : I := Classical.ofNonempty
    have e : LoadAt x π (π (x i)) = univ := filter_true_of_mem fun _ _ => one _ _
    exact (not_le.mpr enough (by simpa only [e,card_univ] using (small (π (x i))).1)).elim
  | @merge π g a b _ _ _ t ih =>
    by_cases q : ∀ c, (LoadAt x (Fuse a b π) c).card ≤ k ∧ (LoadAt y (Fuse a b π) c).card ≤ k
    · exact ih q
    obtain ⟨c,hc⟩ := not_forall.mp q
    have bad : (LoadAt x (Fuse a b π) c).card > k ∨ (LoadAt y (Fuse a b π) c).card > k := by omega
    have z : Nonempty (RedMap F d (Fuse a b π)) := by
      cases t with
      | last h =>
        exact ⟨⟨fun u => {u},fun _ => mem_singleton_self _,fun _ => by simp,by
          intro u v hv
          have ne : v ≠ u := by simpa using hv
          constructor <;> intro _ w l _ _ p q _ _ <;> exact (ne (by grind)).elim⟩⟩
      | merge g => exact ⟨g⟩
    exact ⟨_,z.some,c,bad,fun u =>
      ⟨le_trans (fuse_load _ _ _ _ _) (Nat.add_le_add (small a).1 (small u).1),
       le_trans (fuse_load _ _ _ _ _) (Nat.add_le_add (small a).2 (small u).2)⟩⟩

end
end SparseFO
