module
public import SparseFO.RecipeEvaluation

@[expose] public section
open Function Finset
namespace SparseFO
/-- A test with its rule tree retained as data. A leaf carries a
specific column instruction. A conjunction carries an enumeration. -/
inductive TestScript {P : Type} (M : Ink P → Type 1) :
    ℕ → Finset ℕ → GTest P → Type 1 where
  | eq {q i j} : TestScript M q {i,j} (fun _ _ a => a i = a j)
  | adj {q i j} : TestScript M q {i,j} (fun G _ a => G.E (a i) (a j))
  | dist {q i j d} : d ≤ Span q → TestScript M q {i,j} (CloseTo P i j d)
  | mark {q i A} : M A → TestScript M q {i} (OnInk A i)
  | neg {q U F} : TestScript M q U F → TestScript M q U (fun G S a => ¬ F G S a)
  | all {q U} {I : Type} [Fintype I] [DecidableEq I] {F : I → GTest P} :
      (∀ i, TestScript M q U (F i)) → TestScript M q U (fun G S a => ∀ i, F i G S a)
  | ex {q U z F} : z ∉ U → TestScript M q (insert z U) F →
      TestScript M (q+1) U (Quantify z F)
  | enlarge {q U V F} : U ⊆ V → TestScript M q U F → TestScript M q V F

variable {P : Type} {M N : Ink P → Type 1} {q j : ℕ} {U : Finset ℕ} {F H : GTest P}

theorem script_budget {A : Ink P → Prop} (t : TestScript M q U F)
    (s : ∀ i, M i → A i) : Budget A q U F := by
  induction t with
  | eq => exact .eq
  | adj => exact .adj
  | dist h => exact .dist h
  | mark h => exact .mark (s _ h)
  | neg _ ih => exact .neg ih
  | all _ ih => exact .all ih
  | ex e _ ih => exact .ex e ih
  | enlarge e _ ih => exact .enlarge e ih

def widenScript (s : ∀ i, M i → N i) :
    {q j : ℕ} → {U : Finset ℕ} → {F : GTest P} →
    TestScript M q U F → q ≤ j → TestScript N j U F
  | _,_,_,_,.eq,_ => .eq
  | _,_,_,_,.adj,_ => .adj
  | _,_,_,_,.dist h,l => .dist (h.trans (span_mono l))
  | _,_,_,_,.mark h,_ => .mark (s _ h)
  | _,_,_,_,.neg t,l => .neg (widenScript s t l)
  | _,_,_,_,@TestScript.all _ _ _ _ I fi de g t,l => @TestScript.all _ _ _ _ I fi de g (fun i => widenScript s (t i) l)
  | _,j,_,_,.ex e t,l => by
    cases j with
    | zero => omega
    | succ j => exact .ex e (widenScript s t (Nat.le_of_succ_le_succ l))
  | _,_,_,_,.enlarge e t,l => .enlarge e (widenScript s t l)

def jointScript (a : TestScript M q U F) (b : TestScript M q U H) :
    TestScript M q U (fun G S v => F G S v ∧ H G S v) := by
  let f : Bool → GTest P := fun i => if i then H else F
  have eq : (fun G S v => F G S v ∧ H G S v) = (fun G S v => ∀ i, f i G S v) := by
    funext G S v
    simp [f]
  rw [eq]
  exact .all (F := f) (fun i => by cases i <;> [exact a; exact b])

def signScript (a : TestScript M q U F) (p : Prop) [Decidable p] :
    TestScript M q U (fun G S v => F G S v ↔ p) := by
  by_cases e : p
  · simp only [e,iff_true]; exact a
  simp only [e,iff_false]; exact .neg a

def constantScript (M : Ink P → Type 1) (p : Prop) [Decidable p] :
    TestScript M q U (fun _ _ _ => p) := by
  let t : TestScript M q U (fun _ _ _ => True) := by
    let f : Empty → GTest P := Empty.elim
    have e : (fun _ _ _ => True : GTest P) = fun G S a => ∀ i, f i G S a := by
      funext G S a; simp
    rw [e]
    exact .all (F := f) (fun i => i.elim)
  by_cases e : p
  · simp only [e]; exact t
  simp only [e]
  have e' : (fun _ _ _ => False : GTest P) = (fun _ _ _ => ¬ True) := by simp
  rw [e']
  exact .neg t

end SparseFO
