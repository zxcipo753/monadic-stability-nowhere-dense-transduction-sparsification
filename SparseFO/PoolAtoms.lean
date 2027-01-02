module
public import SparseFO.PoolLanguage

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X R S J I V P Q : Type} {L : ℕ → Type}
    {p : RealFO (PoolLang L) P V} {f : V → I ⊕ J}

def PoolBit (L : ℕ → Type) (P I : Type) (d : Prop) : RealFO L P I :=
  let t : RealFO L P I := .allOf (I := Empty) Empty.elim
  if d then t else .neg t

theorem pool_bit (D : StructureOn L X) (d : Prop) (M : P → Finset X) (a : I → X) :
    RealSat D (PoolBit L P I d) M a ↔ d := by
  by_cases h : d <;> simp [PoolBit,h,RealSat]

theorem pool_left (q : RealFO L P I)
    (h : ∀ (X R : Type) [Nonempty X] [Infinite R] (D : StructureOn L X) (c : R)
      (M : P → Finset (X ⊕ R)) (a : I → X) (u : J → R),
    RealSat (PoolBase D c) p M (Blended f a u) ↔ RealSat D q (LeftPaint M) a) :
    SplitPool p f :=
  ⟨Unit,inferInstance,fun _ => q,fun _ _ _ _ _ => (),by unfold ConsistentPick; intros; rfl,h⟩

theorem pool_right (b : TailPick P J Prop) (e : ConsistentPick b)
    (h : ∀ (X R : Type) [Nonempty X] [Infinite R] (D : StructureOn L X) (c : R)
      (M : P → Finset (X ⊕ R)) (a : I → X) (u : J → R),
    RealSat (PoolBase D c) p M (Blended f a u) ↔ b R c (RightPaint M) u) :
    SplitPool p f :=
  ⟨Prop,inferInstance,PoolBit L P I,b,e,fun _ _ _ _ _ _ _ _ _ =>
    (h _ _ _ _ _ _ _).trans (pool_bit _ _ _ _).symm⟩

theorem pool_equality (f : V → I ⊕ J) (i j : V) :
    SplitPool (.eq (L := PoolLang L) (P := P) i j) f := by
  rcases e : f i with a|a <;> rcases g : f j with b|b
  · apply pool_left (.eq a b)
    intros; simp [RealSat,Blended,e,g]
  · apply pool_left (PoolBit _ _ _ False)
    intros; rw [pool_bit]; simp [RealSat,Blended,e,g]
  · apply pool_left (PoolBit _ _ _ False)
    intros; rw [pool_bit]; simp [RealSat,Blended,e,g]
  apply pool_right (fun _ _ _ _ u => u a = u b) (fun _ _ _ _ _ _ _ _ h => propext (h.2 a b))
  intros; simp [RealSat,Blended,e,g]

theorem pool_mark (f : V → I ⊕ J) (i : P) (j : V) :
    SplitPool (.mark (L := PoolLang L) i j) f := by
  rcases e : f j with a|a
  · apply pool_left (.mark i a)
    intros; simp [RealSat,Blended,e,LeftPaint]
  apply pool_right (fun _ _ _ m u => u a ∈ m i) (by unfold ConsistentPick; intros; rfl)
  intros; simp [RealSat,Blended,e,RightPaint]

theorem pool_atom (f : V → I ⊕ J) {n : ℕ} (s : PoolLang L n) (v : Fin n → V) :
    SplitPool (.atom (P := P) s v) f := by
  rcases s with s|⟨b,j⟩|s
  · by_cases all : ∀ i, ∃ t, f (v i) = .inl t
    · choose t h using all
      apply pool_left (.atom s t)
      intro X R _ _ D c M a u
      change (∃ x, Sum.inl ∘ x = Blended f a u ∘ v ∧ D n s x) ↔ D n s (a ∘ t)
      rw [show Blended f a u ∘ v = Sum.inl ∘ (a ∘ t) by funext i; simp [Blended,h]]
      exact ⟨fun ⟨x,e,g⟩ => (show x = a ∘ t from funext fun i => Sum.inl.inj (congrFun e i)) ▸ g,
        fun g => ⟨_,rfl,g⟩⟩
    obtain ⟨i,hi⟩ := not_forall.mp all
    apply pool_left (PoolBit _ _ _ False)
    intro X R _ _ D c M a u
    rw [pool_bit]
    refine iff_of_false ?_ id
    rintro ⟨x,e,_⟩
    have g : Sum.inl (x i) = Blended f a u (v i) := congrFun e i
    rcases t : f (v i) with z|z
    · exact hi ⟨_,t⟩
    simp [Blended,t] at g
  · cases b
    · apply pool_left (PoolBit _ _ _ (∃ t, f (v j) = .inl t))
      intro X R _ _ D c M a u
      rw [pool_bit]
      change (∃ x, Blended f a u (v j) = .inl x) ↔ _
      cases e : f (v j) <;> simp [Blended,e]
    rcases e : f (v j) with t|t
    · apply pool_left (PoolBit _ _ _ False)
      intro X R _ _ D c M a u
      rw [pool_bit]
      change Blended f a u (v j) = .inr c ↔ _
      simp [Blended,e]
    apply pool_right (fun _ _ c _ u => u t = c) (fun _ _ _ _ _ _ _ _ h => propext (h.1 t))
    intro X R _ _ D c M a u
    change Blended f a u (v j) = .inr c ↔ _
    simp [Blended,e]
  apply pool_left (PoolBit _ _ _ False)
  intros; rw [pool_bit]; exact Iff.rfl

end
end SparseFO
