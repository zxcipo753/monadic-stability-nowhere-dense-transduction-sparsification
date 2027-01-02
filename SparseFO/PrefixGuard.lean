module
public import SparseFO.PrefixLanguage

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {T P V X Y : Type} {n : ℕ}

def wasOld (i : V) : RealFO (StepSymbol L T) P V := .atom .old (fun _ => i)

def oldTest : {n : ℕ} → GraphQuestion T n → RealFO (StepSymbol L T) P (Fin n)
  | _,.eq i j => .eq i j
  | _,.unary t i => .atom (.color t) (fun _ => i)
  | _,.binary _ i j => .atom .edge (Fin.cons i (fun _ => j))
  | _,.bit e => e.elim
  | _,.neg f => .neg (oldTest f)
  | _,.conj f g => .conj (oldTest f) (oldTest g)
  | _,.ex f => .ex (I := Unit) (.conj (wasOld (.inl ()))
      (.subst id (Fin.cons (.inl ()) Sum.inr) (oldTest f)))

variable (D : StructureOn L (Option X)) (G : Facts T Unit Empty Y) (p : X → Y)

theorem old_test (M : P → Finset (Option Y)) (q : GraphQuestion T n) (v : Fin n → Y) :
    RealSat (stepModel D G p) (oldTest q) M (some ∘ v) ↔ Sat G q v := by
  induction q with
  | eq | unary => simp [oldTest,RealSat,stepModel,Sat]
  | binary u i j =>
    cases u
    simp [oldTest,RealSat,stepModel,Sat,Fin.cons_one]
  | bit e => exact e.elim
  | neg _ ih => exact not_congr (ih v)
  | conj _ _ ih jh => exact and_congr (ih v) (jh v)
  | ex q ih =>
    have a (x : Unit → Option Y) (y : Y) (e : x () = some y) :
        Sum.elim x (some ∘ v) ∘ Fin.cons (Sum.inl ()) Sum.inr = some ∘ Fin.cons y v := by
      funext j; cases j using Fin.cases <;> simp [e]
    simp only [oldTest,RealSat,wasOld,stepModel,Sat,Function.comp_apply,Sum.elim_inl,comp_id]
    constructor
    · rintro ⟨x,h,w⟩
      obtain ⟨y,r⟩ := Option.isSome_iff_exists.mp h
      rw [a x y r] at w
      exact ⟨y,(ih _).mp w⟩
    rintro ⟨y,t⟩
    refine ⟨fun _ => some y,rfl,?_⟩
    rw [a _ y rfl]
    exact (ih _).mpr t

def stepDomain (R : GraphReader L T) (i : V) : RealFO (StepSymbol L T) P V :=
  .neg (.conj (wasOld i) (.neg (.subst id (fun _ => i) (oldTest R.domain))))

theorem step_domain (R : GraphReader L T) (e : CorrectGraph G R (prefixReduct D) p)
    (M : P → Finset (Option Y)) (i : V) (v : V → Option Y) :
    RealSat (stepModel D G p) (stepDomain R i) M v ↔ ∃ x, Option.map p x = v i := by
  simp only [stepDomain,RealSat,wasOld,stepModel,comp_def,id_eq]
  cases h : v i with
  | none => exact iff_of_true (fun u => Bool.false_ne_true u.1) ⟨none,rfl⟩
  | some y =>
    have t := (old_test D G p M R.domain (fun _ => y)).trans (e.2.1 y)
    simp only [Function.comp_def] at t
    rw [t]
    simp only [Option.isSome_some,true_and,not_not]
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨some x,rfl⟩
    rintro ⟨_|x,r⟩
    · contradiction
    exact ⟨x,Option.some.inj r⟩

end SparseFO
