module
public import SparseFO.RackCounting

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {K : Structures L} {X : Type} {k : ℕ} {f : Bare L TwoRoles}

def guessWire (w : Wiring f) (p : SignedSample k) : Wiring (GuessFormula f p) :=
  wireRank w p.1.val (.conj (.allOf fun i => wireSign (.subst w) (p.2 i)) (.subst w))

def traceWire (w : Wiring f) (p : SignedSample k) : Wiring (TraceFormula f p) :=
  .conj (.allOf fun _ => .mark)
    (.neg (.ex (.conj .mark (.neg (.subst (wireIff (guessWire w p) (.subst w)))))))

def tracePrice (b : WiredBounds L) (w : Wiring f) (k d : ℕ) :=
  ∑ p : SignedSample k, tuplePrice b (traceWire w p) d

theorem trace_price (b : WiredBounds L) (ok : Controls K b) (w : Wiring f) (d : ℕ)
    [Finite X] (D : StructureOn L X) (mem : K X D) (pos : 0 < k)
    (no : ¬ Tree (AtPair D f) k (fun _ => True)) (A C : Finset X) (ne : A.Nonempty) :
    ((C.image (TraceAt (AtPair D f) A)).card : ℝ) ≤
      tracePrice b w k d * (1 + A.card : ℝ)^(1+tolerance d) := by
  obtain ⟨B,sz,inj⟩ := trace_reps (AtPair D f) A C
  have e := sz.trans (cover_traces D f no A B ne)
  apply le_trans (Nat.cast_le.mpr e)
  rw [tracePrice,Nat.cast_sum,Nat.cast_sum,sum_mul]
  exact sum_le_sum fun p _ => tuple_price b (traceWire w p) ok d pos D mem
    (fun _ => A) A _ (trace_disjoint D f A B inj p)

def ballWire : (r : ℕ) → Wiring (BallTest r)
  | 0 => .eq
  | r+1 => .neg (.conj (.neg (ballWire r))
      (.neg (.ex (.conj (.subst (ballWire r)) .atom))))

def ballRank (b : ℕ → ℕ) (r : ℕ) :=
  treeLimit (graphFrame Empty b) (graph_class b Empty) (wireColors id (ballWire r))

theorem ball_rank (b : ℕ → ℕ) (r : ℕ) (G : X → X → Prop) (s : Simple G) (ne : Nonempty X)
    (ban : ∀ r, ¬ CliqueMinor G r (b r)) :
    ¬ Tree (AtPair (AdjacencyData G) (BallTest r)) (ballRank b r) (fun _ => True) := by
  let M := fun _ : Empty => (∅ : Finset X)
  let D := Colored (AdjacencyData G) (fun i => (M i : Set X))
  have m : graphClass b Empty X D :=
    ⟨_,_,⟨G,⟨ne,ban⟩,s,rfl⟩,rfl⟩
  have same : AtPair D (NameColors id (BallTest r)) = AtPair (AdjacencyData G) (BallTest r) := by
    funext x y
    apply propext
    have t := name_colors (AdjacencyData G) M id (BallTest r) (AtTwo x y)
    rw [Interp,show (Empty.elim : Empty → Finset X) = M from funext fun i => i.elim] at t
    exact t
  rw [← same]
  exact tree_limit (graphFrame Empty b) (graph_class b Empty) (wireColors id (ballWire r)) m

def ballPrice (b : ℕ → ℕ) (r d : ℕ) :=
  tracePrice (graphBounds b) (ballWire r) (ballRank b r) d

theorem ball_price (b : ℕ → ℕ) (r d : ℕ) [Finite X] (G : X → X → Prop)
    (s : Simple G) (ban : ∀ r, ¬ CliqueMinor G r (b r)) (A C : Finset X) (ne : A.Nonempty) :
    ((C.image (TraceAt (fun x => Within G (fun _ => True) x r) A)).card : ℝ) ≤
      ballPrice b r d * (1 + A.card : ℝ)^(1+tolerance d) := by
  have t := ball_rank b r G s ne.to_type ban
  have eq : AtPair (AdjacencyData G) (BallTest r) = fun x => Within G (fun _ => True) x r :=
    funext fun x => funext fun y => propext (ball_test G r x y)
  rw [← eq]
  have ok := graph_bounds b (J := belowMinors b) (fun _ _ h => h.2)
  exact trace_price _ ok (ballWire r) d (AdjacencyData G) ⟨G,⟨ne.to_type,ban⟩,s,rfl⟩
    (Nat.succ_pos _) t A C ne

end SparseFO
