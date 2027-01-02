module
public import SparseFO.DepthCompiler

@[expose] public section
open Function Finset
namespace SparseFO
variable {P : Type} {k : ℕ}

structure QuestionScript (p : GraphQuestion P k) (u : Fin k → ℕ) (U : Finset ℕ) where
  depth : ℕ
  meaning : GTest P
  tree : TestScript ColorSource depth U meaning
  law : ∀ G : Canvas P, (∀ x, G.live x) → ∀ a, Full meaning G a ↔ Sat (graphFacts G) p (a ∘ u)

def graphScript : {k : ℕ} → (p : GraphQuestion P k) → (u : Fin k → ℕ) → (U : Finset ℕ) →
    (∀ j, u j ∈ U) → QuestionScript p u U
  | _,.eq i j,u,U,mem => ⟨0,_,.enlarge (insert_subset (mem i) (singleton_subset_iff.mpr (mem j)))
      .eq,fun _ _ _ => Iff.rfl⟩
  | _,.unary m i,u,U,mem => ⟨0,_,.enlarge (singleton_subset_iff.mpr (mem i))
      (.mark (A := fun G => G.color m) ⟨m,rfl⟩),fun _ _ _ => Iff.rfl⟩
  | _,.binary _ i j,u,U,mem => ⟨0,_,.enlarge (insert_subset (mem i) (singleton_subset_iff.mpr (mem j)))
      .adj,fun _ _ _ => Iff.rfl⟩
  | _,.bit m,_,_,_ => m.elim
  | _,.neg p,u,U,mem =>
    let r := graphScript p u U mem
    ⟨r.depth,_,.neg r.tree,fun G h a => not_congr (r.law G h a)⟩
  | _,.conj p q,u,U,mem =>
    let r := graphScript p u U mem
    let s := graphScript q u U mem
    ⟨max r.depth s.depth,_,jointScript (widenScript (fun _ => id) r.tree (le_max_left _ _))
      (widenScript (fun _ => id) s.tree (le_max_right _ _)),
      fun G h a => and_congr (r.law G h a) (s.law G h a)⟩
  | k,.ex p,u,U,mem => by
    let z := U.sup id + 1
    have lt (x) (m : x ∈ U) : x < z := Nat.lt_succ_of_le (le_sup (f := id) m)
    have free : z ∉ U := fun h => (lt z h).false
    let v : Fin (k+1) → ℕ := Fin.cons z u
    have sub (j) : v j ∈ insert z U := by
      cases j using Fin.cases with
      | zero => exact mem_insert_self _ _
      | succ j => simp [v,mem j]
    let r := graphScript p v _ sub
    refine ⟨r.depth+1,_,.ex free r.tree,fun G h a => ?_⟩
    rw [Full,Quantify,Sat]
    apply exists_congr
    intro y
    have e : update a z y ∘ v = Fin.cons y (a ∘ u) := by
      funext j
      cases j using Fin.cases with
      | zero => simp [v]
      | succ j => simp [v,update_of_ne (lt _ (mem j)).ne]
    exact (and_iff_right (h y)).trans ((r.law G h _).trans (iff_of_eq (congrArg (Sat _ p) e)))

def topScript (p : GraphQuestion P k) := graphScript p (fun _ => 0) (AtSlot true 0)
  (fun _ => by simp [AtSlot])

def emitQuestion (p : GraphQuestion P k) : Σ Q, Recipes Q P :=
  ⟨(topScript p).depth, generateRecipes (u := true) (i := 0) (topScript p).tree⟩

end SparseFO
