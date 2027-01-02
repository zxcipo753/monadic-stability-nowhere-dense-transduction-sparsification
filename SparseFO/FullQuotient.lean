module
public import SparseFO.SizeByProjection

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {Ω : Type 1} {L : ℕ → Type} {W Y : Ω → Type} {A V : Type}
    {D : ∀ o, StructureOn L (W o)} {q : ∀ o, (A → W o) → Y o}

abbrev QuotientLang (_ : ℕ) := ℕ

def Pulls (D : ∀ o, StructureOn L (W o)) (q : ∀ o, (A → W o) → Y o)
    (R : ∀ o, (V → Y o) → Prop) :=
  FamilyTest D (fun o v => R o (Decoded (q o) v))

def uniformKernel (D : ∀ o, StructureOn L (W o)) (q : ∀ o, (A → W o) → Y o) :=
  FamilyTest D (fun o (v : A ⊕ A → _) => q o (v ∘ Sum.inl) = q o (v ∘ Sum.inr))

theorem decoded_equal [Finite V] (same : uniformKernel D q) :
    FamilyTest D (fun o (v : (V × A) ⊕ (V × A) → _) =>
      Decoded (q o) (v ∘ Sum.inl) = Decoded (q o) (v ∘ Sum.inr)) := by
  apply ft_congr (ft_all fun i : V => ft_pre same
    (Sum.map (Prod.mk i) (Prod.mk i)))
  intro o v
  exact funext_iff.symm

variable [Encodable (Σ n, L n)] [Finite A] [Encodable A]

/-- Name the image of each numbered formula, without selecting a
representative. Names for invariant formulas recover their pullbacks. -/
def fullQuotient (D : ∀ o, StructureOn L (W o)) (q : ∀ o, (A → W o) → Y o)
    (o : Ω) : StructureOn QuotientLang (Y o) :=
  fun k j v => ∃ b, Interp (D o) (TestNumber L Empty (Fin k × A) j) b ∧ Decoded (q o) b = v

theorem full_codes (onto : ∀ o, Surjective (q o)) (same : uniformKernel D q) :
    FamilyCodes D (fullQuotient D q) q := by
  refine ⟨onto,same,?_⟩
  intro k j
  exact ft_ex (ft_and (ft_pre (ft_test D (TestNumber L Empty (Fin k × A) j)) Sum.inl)
    (decoded_equal same))

omit [Finite A] in
theorem pull_names [Finite V] (onto : ∀ o, Surjective (q o))
    {R : ∀ o, (V → Y o) → Prop} (p : Pulls D q R) :
    FamilyTest (fullQuotient D q) R := by
  let f := IndexEnum V
  have pp : FamilyTest D (fun o (v : Fin (EnumSize V) × A → _) => R o (Decoded (q o) v ∘ f)) :=
    ft_pre p (Prod.map f id)
  obtain ⟨j,t⟩ := family_number pp
  refine ⟨.atom (k := EnumSize V) j f.symm,?_⟩
  intro o v
  change (∃ b, Interp (D o) (TestNumber L Empty (Fin (EnumSize V) × A) j) b ∧
    Decoded (q o) b = v ∘ f.symm) ↔ _
  constructor
  · rintro ⟨b,h,e⟩
    have := (t o b).mp h
    rw [e] at this
    simpa [comp_assoc] using this
  intro h
  choose b eq using fun i => onto o (v (f.symm i))
  have u : Decoded (q o) (fun z => b z.1 z.2) = v ∘ f.symm := funext eq
  refine ⟨_,(t _ _).mpr ?_,u⟩
  rw [u]
  simpa [comp_assoc] using h

end
end SparseFO
