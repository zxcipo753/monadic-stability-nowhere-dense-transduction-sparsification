module
public import SparseFO.FullQuotient

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {Ω : Type 1} {L : ℕ → Type} {W Y : Ω → Type} {A V : Type}
    {D : ∀ o, StructureOn L (W o)} {q : ∀ o, (A → W o) → Y o} {r : ∀ o, Y o → W o}

structure ProjectionData (D : ∀ o, StructureOn L (W o)) (q : ∀ o, (A → W o) → Y o)
    (r : ∀ o, Y o → W o) : Prop where
  down : ∀ o, Surjective (q o)
  up : ∀ o, Surjective (r o)
  same : uniformKernel D q
  read : FamilyTest D (fun o (v : Unit ⊕ A → _) => v (.inl ()) = r o (q o (v ∘ Sum.inr)))

variable (h : ProjectionData D q r)
include h

theorem pull_projection [Finite V] {R : ∀ o, (V → W o) → Prop} (p : FamilyTest D R) :
    Pulls D q (fun o v => R o (r o ∘ v)) := by
  let f : V → (Unit ⊕ A → V ⊕ (V × A)) :=
    fun i => Sum.elim (fun _ => .inl i) (fun a => .inr (i,a))
  apply ft_congr (ft_ex (ft_and (ft_pre p Sum.inl) (ft_all (fun i => ft_pre h.read (f i)))))
  intro o v
  change (∃ b, R o b ∧ ∀ i, b i = r o (Decoded (q o) v i)) ↔ _
  exact ⟨fun ⟨b,e,t⟩ => (congrArg (R o) (show b = r o ∘ Decoded (q o) v from funext t)).mp e,
    fun e => ⟨_,e,fun _ => rfl⟩⟩

theorem projection_diagram [Finite A] :
    Pulls D q (fun o (v : Unit ⊕ A → _) => v (.inl ()) = q o (r o ∘ v ∘ Sum.inr)) := by
  let f : A → Unit ⊕ A → A ⊕ ((Unit ⊕ A) × A) :=
    fun i => Sum.elim (fun _ => .inl i) (fun a => .inr (.inr i,a))
  let g : A ⊕ A → A ⊕ ((Unit ⊕ A) × A) :=
    Sum.elim (fun a => .inr (.inl (),a)) Sum.inl
  apply ft_congr (ft_ex (ft_and (ft_pre h.same g) (ft_all fun i => ft_pre h.read (f i))))
  intro o v
  let d := Decoded (q o) v
  change (∃ b, d (.inl ()) = q o b ∧ ∀ i, b i = r o (d (.inr i))) ↔
    d (.inl ()) = q o (r o ∘ d ∘ Sum.inr)
  exact ⟨fun ⟨_,t,u⟩ => t.trans (congrArg (q o) (funext u)),fun e => ⟨_,e,fun _ => rfl⟩⟩

theorem full_presents [Finite A] [Encodable A] [Encodable (Σ n, L n)] :
    ∃ p, ∀ o, Presents p (D o) (fullQuotient D q o) (q o) (r o) := by
  obtain ⟨d,td⟩ := family_codes (full_codes h.down h.same)
  let e : ∀ o, (Unit → Y o) → W o := fun o a => r o (a ())
  have up : FamilyCodes (fullQuotient D q) D e := by
    refine ⟨fun o x => ?_,?_,?_⟩
    · obtain ⟨y,t⟩ := h.up o x
      exact ⟨Point y,t⟩
    · exact pull_names h.down (pull_projection h (ft_eq (I := Unit ⊕ Unit) D (.inl ()) (.inr ())))
    intro n z
    let a : Fin n → Fin n × Unit := fun i => (i,())
    exact pull_names h.down (pull_projection h (ft_test D (.atom z a)))
  obtain ⟨u,tu⟩ := family_codes up
  obtain ⟨g,tg⟩ := pull_names h.down (projection_diagram h)
  exact ⟨⟨d,u,g⟩,fun o => ⟨td o,tu o,fun x v => tg o (Sum.elim (Point x) v)⟩⟩

end
end SparseFO
