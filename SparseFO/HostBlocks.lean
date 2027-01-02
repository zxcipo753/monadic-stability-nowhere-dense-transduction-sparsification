module
public import SparseFO.HostFormula

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {T P V W I : Type} {R : GraphReader L T}

def bindProperty (F : InputProperty L P (I ⊕ V)) : InputProperty L P V :=
  fun D M v => ∃ u, F D M (Sum.elim u v)

theorem host_block [Finite I] {F : InputProperty L P (I ⊕ V)} (h : OnHost R F) :
    OnHost R (bindProperty F) := by
  revert V
  refine Finite.induction_empty_option
    (P := fun I => ∀ {V : Type} {F : InputProperty L P (I ⊕ V)}, OnHost R F → OnHost R (bindProperty F))
    ?_ ?_ ?_ I
  · intro A B e ih V F h
    have t := ih (host_variables h (Sum.map e.symm id))
    intro n b
    obtain ⟨p,a⟩ := t n b
    refine ⟨p,?_⟩
    intro X Y D G f g M v u eq
    apply (a g M v u eq).trans
    constructor
    · rintro ⟨w,yes⟩
      refine ⟨w ∘ e.symm,?_⟩
      have z : Sum.elim w v ∘ Sum.map e.symm id = Sum.elim (w ∘ e.symm) v := by
        funext i; cases i <;> rfl
      rwa [← z]
    rintro ⟨w,yes⟩
    refine ⟨w ∘ e,?_⟩
    have z : Sum.elim (w ∘ e) v ∘ Sum.map e.symm id = Sum.elim w v := by
      funext i; cases i <;> simp
    exact (congrArg (F D M) z).mpr yes
  · intro V F h n b
    obtain ⟨p,t⟩ := h n (Sum.elim PEmpty.elim b)
    refine ⟨p,?_⟩
    intro X Y D G f g M v u eq
    have a (w : PEmpty → X) := t g M (Sum.elim w v) u (by
      rintro (i|i)
      · exact i.elim
      exact eq i)
    exact ⟨fun e => ⟨PEmpty.elim,(a _).mp e⟩,fun ⟨w,e⟩ => (a w).mpr e⟩
  intro A _ ih V F h
  let r : Option A ⊕ V → A ⊕ Option V := Sum.elim
    (fun i => i.elim (.inr none) Sum.inl) (fun j => .inr (some j))
  have t := host_one (ih (host_variables h r))
  intro n b
  obtain ⟨p,a⟩ := t n b
  refine ⟨p,?_⟩
  intro X Y D G f g M v u eq
  apply (a g M v u eq).trans
  have z (x : X) (w : A → X) :
      Sum.elim w (fun i : Option V => i.elim x v) ∘ r =
        Sum.elim (fun i : Option A => i.elim x w) v := by
    funext i; rcases i with (_|_)|_ <;> rfl
  constructor
  · rintro ⟨x,w,e⟩
    refine ⟨fun i => i.elim x w,?_⟩
    rwa [← z]
  rintro ⟨w,e⟩
  refine ⟨w none,w ∘ some,?_⟩
  have l : (fun i : Option A => i.elim (w none) (w ∘ some)) = w := by
    funext i; cases i <;> rfl
  change F D M (Sum.elim (w ∘ some) (fun i : Option V => i.elim (w none) v) ∘ r)
  rwa [z,l]

end SparseFO
