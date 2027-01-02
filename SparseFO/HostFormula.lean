module
public import SparseFO.GraphQuestions
public import SparseFO.WindowTape

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {T P V W X Y : Type} {k n : ℕ}

def shiftQuery : {k n : ℕ} → (Fin k → Fin n) → GraphQuestion T k → GraphQuestion T n
  | _,_,b,.eq i j => .eq (b i) (b j)
  | _,_,b,.unary u i => .unary u (b i)
  | _,_,b,.binary c i j => .binary c (b i) (b j)
  | _,_,_,.bit e => e.elim
  | _,_,b,.conj p q => .conj (shiftQuery b p) (shiftQuery b q)
  | _,_,b,.neg p => .neg (shiftQuery b p)
  | _,_,b,.ex p => .ex (shiftQuery (Fin.cons 0 (Fin.succ ∘ b)) p)

theorem shift_query (G : Facts T Unit Empty Y) (p : GraphQuestion T k)
    (b : Fin k → Fin n) (a : Fin n → Y) :
    Sat G (shiftQuery b p) a ↔ Sat G p (a ∘ b) := by
  induction p generalizing n with
  | eq | unary | binary => exact Iff.rfl
  | bit e => exact e.elim
  | neg _ ih => exact not_congr (ih b _)
  | conj _ _ ih jh => exact and_congr (ih b _) (jh b _)
  | ex p ih =>
    refine exists_congr fun y => (ih (Fin.cons 0 (Fin.succ ∘ b)) (Fin.cons y a)).trans ?_
    apply iff_of_eq
    apply congrArg (Sat G p)
    funext i
    cases i using Fin.cases <;> simp

def markedHost (G : Facts T Unit Empty Y) (f : X → Y) (M : P → Finset X) :
    Facts (T ⊕ P) Unit Empty Y :=
  ⟨Sum.elim G.unary (fun p y => ∃ x ∈ M p, f x = y),G.binary,Empty.elim⟩

theorem shift_host (G : Facts T Unit Empty Y) (f : X → Y) (M : P → Finset X)
    (p : GraphQuestion T k) (b : Fin k → Fin n) (a : Fin n → Y) :
    Sat (markedHost G f M) (Recolor Sum.inl (shiftQuery b p)) a ↔ Sat G p (a ∘ b) :=
  (recolor (H := markedHost G f M) (G := G) Sum.inl rfl (fun _ _ => Iff.rfl) _ _).trans (shift_query G p b a)

abbrev InputProperty (L : ℕ → Type) (P V : Type) :=
  ∀ {X : Type}, StructureOn L X → (P → Finset X) → (V → X) → Prop

def OnHost (R : GraphReader L T) (F : InputProperty L P V) :=
  ∀ n (b : V → Fin n), ∃ p : GraphQuestion (T ⊕ P) n,
    ∀ {X Y : Type} {D : StructureOn L X} {G : Facts T Unit Empty Y} {f : X → Y},
      CorrectGraph G R D f → ∀ M v a, (∀ i, a (b i) = f (v i)) →
        (Sat (markedHost G f M) p a ↔ F D M v)

variable {R : GraphReader L T}

theorem host_variables {F : InputProperty L P V} (h : OnHost R F) (u : V → W) :
    OnHost R (P := P) (V := W) (fun D M w => F D M (w ∘ u)) := by
  intro n b
  obtain ⟨p,t⟩ := h n (b ∘ u)
  exact ⟨p,fun e M v a d => t e M _ a (fun i => d (u i))⟩

theorem host_one {F : InputProperty L P (Option V)} (h : OnHost R F) :
    OnHost R (P := P) (V := V)
      (fun D M v => ∃ x, F D M (fun i => i.elim x v)) := by
  intro n b
  obtain ⟨p,t⟩ := h (n+1) (fun i => i.elim 0 (Fin.succ ∘ b))
  refine ⟨.ex (.conj (Recolor Sum.inl (shiftQuery (fun _ => 0) R.domain)) p),?_⟩
  intro X Y D G f e M v a ok
  have sub (x : X) := t e M (fun i => i.elim x v) (Fin.cons (f x) a) (by
    intro i; cases i <;> simp [ok])
  have guardAt (y : Y) := (shift_host G f M R.domain (fun _ => 0) (Fin.cons y a)).trans
    (show Sat G R.domain (Fin.cons y a ∘ fun _ => 0) ↔ ∃ x, f x = y from by
      simpa only [Function.comp_def,Fin.cons_zero] using e.2.1 y)
  constructor
  · rintro ⟨y,g,r⟩
    obtain ⟨x,rfl⟩ := (guardAt y).mp g
    exact ⟨x,(sub x).mp r⟩
  rintro ⟨x,r⟩
  exact ⟨_,(guardAt _).mpr ⟨x,rfl⟩,(sub x).mpr r⟩

end SparseFO
