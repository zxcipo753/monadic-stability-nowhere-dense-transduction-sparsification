module
public import SparseFO.HostTranslation
public import SparseFO.Feed

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} {T P X Y : Type} {n : ℕ} (R : GraphReader L T)

/-- Slots are pushed on the left. The original variables retain their
relative order under every push. -/
def frontSlots (n : ℕ) : (k : ℕ) → Fin k ⊕ Fin n → Fin (n+k)
  | 0 => Sum.elim Fin.elim0 id
  | k+1 => Sum.elim
    (Fin.cons 0 (fun i => (frontSlots n k (.inl i)).succ))
    (fun i => (frontSlots n k (.inr i)).succ)

def domainCode (P : Type) (n : ℕ) : GraphQuestion (T ⊕ P) (n+1) :=
  Recolor Sum.inl (shiftQuery (fun _ => 0) R.domain)

def bindFront : (k : ℕ) → GraphQuestion (T ⊕ P) (n+k) → GraphQuestion (T ⊕ P) n
  | 0,p => p
  | k+1,p => bindFront k (.ex (.conj (domainCode R P (n+k)) p))

theorem front_block {D : StructureOn L X} {G : Facts T Unit Empty Y} {f : X → Y}
    (h : CorrectGraph G R D f) (M : P → Finset X) (a : Fin n → Y) (k : ℕ)
    (p : GraphQuestion (T ⊕ P) (n+k)) :
    Sat (markedHost G f M) (bindFront R k p) a ↔
    ∃ (w : Fin k → X) (b : Fin (n+k) → Y),
      (∀ i, b (frontSlots n k (.inl i)) = f (w i)) ∧
      (∀ i, b (frontSlots n k (.inr i)) = a i) ∧ Sat (markedHost G f M) p b := by
  induction k with
  | zero =>
    rw [bindFront]
    constructor
    · exact fun e => ⟨Fin.elim0,a,fun i => i.elim0,fun _ => rfl,e⟩
    rintro ⟨_,b,_,g,t⟩
    have : b = a := funext g
    exact this ▸ t
  | succ k ih =>
    rw [bindFront,ih]
    have guardAt (b : Fin (n+k) → Y) (y : Y) :
        Sat (markedHost G f M) (domainCode R P (n+k)) (Fin.cons y b) ↔ ∃ x, f x = y :=
      (shift_host G f M R.domain (fun _ => 0) (Fin.cons y b)).trans (by
        simpa only [Function.comp_def,Fin.cons_zero] using h.2.1 y)
    constructor
    · rintro ⟨w,b,u,v,y,e,t⟩
      obtain ⟨x,rfl⟩ := (guardAt b y).mp e
      refine ⟨Fin.cons x w,Fin.cons (f x) b,?_,?_,t⟩
      · intro i
        cases i using Fin.cases with
        | zero => simp [frontSlots]
        | succ j => simpa [frontSlots] using u j
      exact fun i => by simpa [frontSlots] using v i
    rintro ⟨w,b,u,v,t⟩
    refine ⟨w ∘ Fin.succ,b ∘ Fin.succ,?_,?_,b 0,?_,?_⟩
    · intro i
      simpa [frontSlots] using u i.succ
    · exact fun i => by simpa [frontSlots] using v i
    · exact (guardAt _ _).mpr ⟨w 0,by simpa [frontSlots] using (u 0).symm⟩
    have eq : Fin.cons (b 0) (b ∘ Fin.succ) = b := by
      funext i
      cases i using Fin.cases <;> simp
    rwa [eq]

end SparseFO
