module
public import SparseFO.LayerStability
public import SparseFO.TemplateActions

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

abbrev PoolLang (L : ℕ → Type) (n : ℕ) :=
  L n ⊕ (Bool × Fin n) ⊕ (ℕ × (Σ k, Fin k ⊕ Unit → Fin n))

variable {X R S J I V P Q : Type} {L : ℕ → Type}

def PoolBase (D : StructureOn L X) (c : R) : StructureOn (PoolLang L) (X ⊕ R) :=
  fun n r v => Sum.elim (fun s => ∃ a, Sum.inl ∘ a = v ∧ D n s a)
    (Sum.elim (fun b => if b.1 then v b.2 = .inr c else ∃ x, v b.2 = .inl x)
      (fun _ => False)) r

def Blended (f : V → I ⊕ J) (a : I → X) (b : J → R) : V → X ⊕ R := Sum.map a b ∘ f

def LikeTail (c : R) (d : S) (u : J → R) (v : J → S) :=
  (∀ i, u i = c ↔ v i = d) ∧ ∀ i j, u i = u j ↔ v i = v j

theorem tail_back [Finite J] [Finite I] [Infinite S] (c : R) (d : S)
    {u : J → R} {v : J → S} (h : LikeTail c d u v) (w : I → R) :
    ∃ z : I → S, LikeTail c d (Sum.elim w u) (Sum.elim z v) := by
  let r := Sum.elim (fun _ : Unit => c) u
  let s := Sum.elim (fun _ : Unit => d) v
  have same (i j) : r i = r j ↔ s i = s j := by
    rcases i with i|i <;> rcases j with j|j
    · exact iff_of_true rfl rfl
    · exact eq_comm.trans ((h.1 j).trans eq_comm)
    · exact h.1 i
    exact h.2 i j
  let A := Set.range w
  let B := (Set.range s)ᶜ
  let _ : Finite ↥A := Set.finite_range w
  let _ : Infinite ↥B := (Set.finite_range s).infinite_compl.to_subtype
  let e : ↥A ↪ ↥B := (Finite.exists_equiv_fin ↥A).choose_spec.some.toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding ↥B))
  let g (i : I) : ↥A := ⟨w i,i,rfl⟩
  let z := fun i => if h : w i ∈ Set.range r then s h.choose else (e (g i)).val
  have old (i j) : z i = s j ↔ w i = r j := by
    unfold z
    split
    · next t => rw [← same,t.choose_spec]
    · next t => exact iff_of_false (fun a => (e (g i)).property ⟨_,a.symm⟩) (fun a => t ⟨_,a.symm⟩)
  have fresh (i j) : z i = z j ↔ w i = w j := by
    by_cases a : w i ∈ Set.range r
    · rw [show z i = _ from (old i a.choose).mpr a.choose_spec.symm,eq_comm,old,a.choose_spec,eq_comm]
    by_cases b : w j ∈ Set.range r
    · rw [show z j = _ from (old j b.choose).mpr b.choose_spec.symm,old,b.choose_spec]
    simp only [z,dite_eq_right a,dite_eq_right b,Subtype.val_inj,e.injective.eq_iff]
    exact Subtype.ext_iff
  refine ⟨z,?_,?_⟩
  · rintro (i|i)
    · exact (old i (.inl ())).symm
    exact h.1 i
  rintro (i|i) (j|j)
  · exact (fresh i j).symm
  · exact (old i (.inr j)).symm
  · exact eq_comm.trans ((old j (.inr i)).symm.trans eq_comm)
  exact h.2 i j

def TailPick (P J A : Type) := ∀ (R : Type) [Infinite R], R → (P → Set R) → (J → R) → A

def ConsistentPick {A : Type} (b : TailPick P J A) :=
  ∀ (R S : Type) [Infinite R] [Infinite S] (c : R) (d : S) (u : J → R) (v : J → S),
    LikeTail c d u v → b R c (fun _ => ∅) u = b S d (fun _ => ∅) v

def LeftPaint (M : P → Finset (X ⊕ R)) : P → Finset X :=
  fun p => (M p).preimage Sum.inl Sum.inl_injective.injOn

def RightPaint (M : P → Finset (X ⊕ R)) : P → Set R := fun p => {x | Sum.inr x ∈ M p}

def SplitPool (p : RealFO (PoolLang L) P V) (f : V → I ⊕ J) :=
  ∃ (A : Type) (_ : Finite A) (q : A → RealFO L P I) (b : TailPick P J A), ConsistentPick b ∧
    ∀ (X R : Type) [Nonempty X] [Infinite R] (D : StructureOn L X) (c : R)
      (M : P → Finset (X ⊕ R)) (a : I → X) (u : J → R),
    RealSat (PoolBase D c) p M (Blended f a u) ↔
      RealSat D (q (b R c (RightPaint M) u)) (LeftPaint M) a

end
end SparseFO
