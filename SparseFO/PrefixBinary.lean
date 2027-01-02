module
public import SparseFO.PrefixSparse

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {T X Y : Type} {n : ℕ}

abbrev SmallTags (L : ℕ → Type) (T : Type) := StepSymbol L T 0 ⊕ StepSymbol L T 1

theorem small_tags [Finite (Σ n, L n)] [Finite T] : Finite (SmallTags L T) := by
  let _ : Finite (Σ n, StepSymbol L T n) := step_finite
  have h (n) : Finite (StepSymbol L T n) :=
    Finite.of_injective (fun r : StepSymbol L T n => Sigma.mk (β := StepSymbol L T) n r)
      (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
  let _ := h 0
  let _ := h 1
  unfold SmallTags
  infer_instance

/-- A nullary bit is repeated everywhere. The new point is always
present, even when the previous real sort was empty. -/
def smallGraph (D : StructureOn L (Option X)) (G : Facts T Unit Empty Y) (p : X → Y) :
    Facts (SmallTags L T) Unit Empty (Option Y) where
  unary := Sum.elim (fun r _ => stepModel D G p 0 r Fin.elim0)
    (fun r x => stepModel D G p 1 r (fun _ => x))
  binary := fun _ => addIsolate (G.binary ())
  bit := Empty.elim

def smallQuestion : {n : ℕ} → StepSymbol L T n → GraphQuestion (SmallTags L T) n
  | 0,r => .ex (.unary (.inl r) 0)
  | 1,r => .unary (.inr r) 0
  | _+2,_ => .binary () 0 1

def smallReader (L : ℕ → Type) (T : Type) : GraphReader (StepSymbol L T) (SmallTags L T) :=
  ⟨.eq 0 0,fun _ r => smallQuestion r⟩

theorem small_question (D : StructureOn L (Option X)) (G : Facts T Unit Empty Y) (p : X → Y)
    (r : StepSymbol L T n) (b : n ≤ 1) (v : Fin n → Option Y) :
    Sat (smallGraph D G p) (smallQuestion r) v ↔ stepModel D G p n r v := by
  rcases n with _|(_|n)
  · have e : Fin.elim0 = v := funext fun i => i.elim0
    change (∃ _ : Option Y, stepModel D G p 0 r Fin.elim0) ↔ _
    rw [e]; exact exists_const _
  · have e : (fun _ : Fin 1 => v 0) = v := funext fun i => congrArg v (Fin.ext (by simp))
    exact iff_of_eq (congrArg (stepModel D G p 1 r) e)
  omega

theorem binary_step (b : ∀ n, L n → n ≤ 2) (D : StructureOn L (Option X))
    (G : Facts T Unit Empty Y) (p : X → Y) :
    CorrectGraph (smallGraph D G p) (smallReader L T) (stepModel D G p) id := by
  refine ⟨injective_id,fun x => iff_of_true rfl ⟨x,rfl⟩,?_⟩
  intro n r v
  cases r with
  | old | color => exact small_question D G p _ le_rfl v
  | edge => exact Iff.rfl
  | @cut k r J h =>
    obtain ⟨j,t⟩ := h
    have lt := Fintype.card_lt_of_injective_not_surjective
      (Subtype.val : OldPosition J → Fin k) Subtype.val_injective (fun sur => by
        obtain ⟨i,e⟩ := sur j; exact i.property (e.symm ▸ t))
    rw [Fintype.card_fin] at lt
    exact small_question D G p _ (Nat.le_of_lt_succ (lt.trans_le (b k r))) v

end SparseFO
