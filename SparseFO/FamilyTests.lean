module
public import SparseFO.UniformPanel
public import SparseFO.DependentSorts

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L T : ℕ → Type} {W Y : Ω → Type} {I J : Type}
    {D : ∀ o, StructureOn L (W o)} {E : ∀ o, StructureOn T (Y o)}
    {R S : ∀ o, (I → W o) → Prop}

def RealFamily {Ω : Type 1} {L : ℕ → Type} {W : Ω → Type}
    (D : ∀ o, StructureOn L (W o)) : Structures L :=
  fun X F => ∃ o, (⟨X,F⟩ : Σ X, StructureOn L X) = ⟨W o,D o⟩

theorem family_mem (D : ∀ o, StructureOn L (W o)) (o : Ω) : RealFamily D _ (D o) :=
  ⟨o,rfl⟩

def FamilyTest (D : ∀ o, StructureOn L (W o)) (R : ∀ o, (I → W o) → Prop) :=
  ∃ p : Bare L I, ∀ o v, Interp (D o) p v ↔ R o v

theorem ft_congr (h : FamilyTest D R) (e : ∀ o v, R o v ↔ S o v) : FamilyTest D S := by
  obtain ⟨p,h⟩ := h
  exact ⟨p,fun o v => (h o v).trans (e o v)⟩

theorem ft_pre (h : FamilyTest D R) (f : I → J) :
    FamilyTest D (fun o v => R o (v ∘ f)) := by
  obtain ⟨p,h⟩ := h
  exact ⟨.subst id f p,fun o v => h _ _⟩

theorem ft_eq (D : ∀ o, StructureOn L (W o)) (i j : I) :
    FamilyTest D (fun _ v => v i = v j) :=
  ⟨.eq i j,fun _ _ => Iff.rfl⟩

theorem ft_test (D : ∀ o, StructureOn L (W o)) (p : Bare L I) :
    FamilyTest D (fun o => Interp (D o) p) := ⟨p,fun _ _ => Iff.rfl⟩

theorem ft_not (h : FamilyTest D R) : FamilyTest D (fun o v => ¬ R o v) := by
  obtain ⟨p,h⟩ := h
  exact ⟨.neg p,fun _ _ => not_congr (h _ _)⟩

theorem ft_and (h : FamilyTest D R) (g : FamilyTest D S) :
    FamilyTest D (fun o v => R o v ∧ S o v) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,g⟩ := g
  exact ⟨.conj p q,fun _ _ => and_congr (h _ _) (g _ _)⟩

theorem ft_or (h : FamilyTest D R) (g : FamilyTest D S) :
    FamilyTest D (fun o v => R o v ∨ S o v) :=
  ft_congr (ft_not (ft_and (ft_not h) (ft_not g))) (by intros; tauto)

theorem ft_all [Finite J] {F : J → ∀ o, (I → W o) → Prop} (h : ∀ j, FamilyTest D (F j)) :
    FamilyTest D (fun o v => ∀ j, F j o v) := by
  unfold FamilyTest at h
  choose p e using h
  exact ⟨.allOf p,fun _ _ => forall_congr' fun _ => e _ _ _⟩

theorem ft_some [Finite J] {F : J → ∀ o, (I → W o) → Prop} (h : ∀ j, FamilyTest D (F j)) :
    FamilyTest D (fun o v => ∃ j, F j o v) :=
  ft_congr (ft_not (ft_all fun j => ft_not (h j))) (by intros; simp)

theorem ft_const (D : ∀ o, StructureOn L (W o)) (p : Prop) :
    FamilyTest D (fun _ (_ : I → _) => p) := by
  have h : FamilyTest D (fun _ (_ : I → _) => True) :=
    ⟨.allOf (I := Empty) Empty.elim,fun _ _ => iff_of_true (fun i => i.elim) trivial⟩
  by_cases e : p
  · exact ft_congr h (by simp [e])
  exact ft_congr (ft_not h) (by simp [e])

theorem ft_ex [Finite J] {F : ∀ o, (J ⊕ I → W o) → Prop} (h : FamilyTest D F) :
    FamilyTest D (fun o v => ∃ a, F o (Sum.elim a v)) := by
  obtain ⟨p,h⟩ := h
  exact ⟨.ex p,fun _ _ => exists_congr fun _ => h _ _⟩

variable {A : Type} {q : ∀ o, (A → W o) → Y o}

structure FamilyCodes (D : ∀ o, StructureOn L (W o)) (E : ∀ o, StructureOn T (Y o))
    (q : ∀ o, (A → W o) → Y o) : Prop where
  onto : ∀ o, Surjective (q o)
  same : FamilyTest D (fun o (v : A ⊕ A → _) => q o (v ∘ Sum.inl) = q o (v ∘ Sum.inr))
  atom : ∀ n r, FamilyTest D (fun o v => E o n r (Decoded (q o) v))

theorem family_codes (h : FamilyCodes D E q) :
    ∃ s : CodeTests L T A, ∀ o, RealizesCodes s (D o) (E o) (q o) := by
  obtain ⟨p,e⟩ := h.same
  have t := h.atom
  unfold FamilyTest at t
  choose b g using t
  exact ⟨⟨p,b⟩,fun o => ⟨h.onto o,fun a c => e o (Sum.elim a c),fun n r => g n r o⟩⟩

theorem family_pull [Finite A] (h : FamilyCodes D E q) {P : Type} (p : RealFO T P I) :
    FamilyTest D (fun o v => RealSat (E o) p (fun _ => ∅) (Decoded (q o) v)) := by
  induction p with
  | eq i j => exact ft_pre h.same (Sum.elim (Prod.mk i) (Prod.mk j))
  | atom r f => exact ft_pre (h.atom _ r) (Prod.map f id)
  | mark => exact ft_congr (ft_const D False) (by simp [RealSat])
  | neg _ ih => exact ft_not ih
  | conj _ _ ih jh => exact ft_and ih jh
  | allOf _ ih => exact ft_all ih
  | subst _ f _ ih => exact ft_pre ih (Prod.map f id)
  | @ex P I J _ p ih =>
    let f : (J ⊕ I) × A → (J × A) ⊕ (I × A) :=
      fun z => Sum.elim (fun i => .inl (i,z.2)) (fun j => .inr (j,z.2)) z.1
    apply ft_congr (ft_ex (ft_pre ih f))
    intro o v
    have step (u : J × A → W o) : Decoded (q o) (Sum.elim u v ∘ f) =
        Sum.elim (Decoded (q o) u) (Decoded (q o) v) := by funext i; cases i <;> rfl
    simp only [step,RealSat]
    constructor
    · exact fun ⟨u,g⟩ => ⟨_,g⟩
    rintro ⟨a,g⟩
    choose b e using fun j => h.onto o (a j)
    refine ⟨fun z => b z.1 z.2,?_⟩
    rwa [show Decoded (q o) (fun z : J × A => b z.1 z.2) = a from funext e]

end
end SparseFO
