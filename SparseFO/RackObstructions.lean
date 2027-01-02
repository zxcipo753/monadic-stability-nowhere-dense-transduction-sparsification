module
public import SparseFO.RackRefute

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {K : Structures L} {X P V : Type} {r : Bare L TwoRoles}

def ladderGoal (r : Bare L TwoRoles) (n : ℕ) : Bare L Empty :=
  .ex (I := Fin n ⊕ Fin n) (.allOf fun i => .allOf fun j =>
    QIff (EdgeInstance r (.inl (.inl i)) (.inl (.inr j))) (QConst (i ≤ j)))

def ladderWire (u : Wiring r) (n : ℕ) : Wiring (ladderGoal r n) :=
  .ex (.allOf fun _ => .allOf fun _ => wireIff (.subst u) wireConst)

theorem ladder_goal (D : StructureOn L X) (n : ℕ) :
    Interp D (ladderGoal r n) Empty.elim ↔ Ladder (AtPair D r) n := by
  let s := fun (v : Fin n ⊕ Fin n → X) => Sum.elim v (Empty.elim : Empty → X)
  have edge (v : Fin n ⊕ Fin n → X) (i j : Fin n) :=
    (q_iff D (EdgeInstance r (.inl (.inl i)) (.inl (.inr j))) (QConst (i ≤ j)) (s v))
  constructor
  · rintro ⟨v,u⟩
    refine ⟨v ∘ Sum.inl,v ∘ Sum.inr,fun i j => ?_⟩
    have h := (edge v i j).mp (u i j)
    rw [edge_instance,q_const] at h
    exact h
  rintro ⟨a,b,h⟩
  refine ⟨Sum.elim a b,fun i j => (edge _ i j).mpr ?_⟩
  rw [edge_instance,q_const]
  exact h i j

theorem no_ladder_goals (low : SingletonBounds K) (r : Bare L TwoRoles) :
    Refutable (ladderGoal r) K := by
  let p : BlockFO L Empty 1 1 := .subst id (Sum.map (fun _ => 0) (fun _ => 0)) r
  obtain ⟨n,ban⟩ := low Empty p
  refine ⟨n,?_⟩
  intro X D mem g
  obtain ⟨a,b,t⟩ := (ladder_goal D n).mp g
  apply ban _ _ mem (fun _ => ∅)
  exact ⟨fun i _ => a i,fun j _ => b j,fun i j => by
    have eq : Sum.elim (fun _ : Fin 1 => a i) (fun _ : Fin 1 => b j) ∘
        Sum.map (fun _ : Unit => 0) (fun _ : Unit => 0) = AtTwo (a i) (b j) :=
      funext fun k => by cases k <;> rfl
    simp only [Evaluate,p,RealSat,eq]; exact t i j⟩

def ladderLimit (F : GroundFamily K) (low : SingletonBounds K) (u : Wiring r) :=
  refutedNumber F (ladderWire u) (no_ladder_goals low r)

theorem ladder_limit (F : GroundFamily K) (low : SingletonBounds K) (u : Wiring r)
    {D : StructureOn L X} (mem : K X D) : ¬ Ladder (AtPair D r) (ladderLimit F low u) :=
  fun h => (refuted_number F (ladderWire u) (no_ladder_goals low r)).2 _ _ mem
    ((ladder_goal D _).mpr h)

def wireSign {p : Bare L V} (u : Wiring p) : (b : Option Bool) → Wiring (SignedTest p b)
  | none => wireAlways
  | some false => .neg u
  | some true => u

def wireRank (u : Wiring r) : (d : ℕ) → {V : Type} → {p : Bare L (Unit ⊕ V)} →
    Wiring p → Wiring (RankFormula r d p)
  | 0,_,_,t => .ex t
  | d+1,_,_,t => .ex (.conj
      (wireRank u d (.conj (.subst t) (.subst u)))
      (wireRank u d (.conj (.subst t) (.neg (.subst u)))))

def treeGoal (r : Bare L TwoRoles) (n : ℕ) : Bare L Empty :=
  RankFormula r (n+1) (AlwaysFO _ _ _)

theorem tree_goal (D : StructureOn L X) (n : ℕ) :
    Interp D (treeGoal r n) Empty.elim ↔ Tree (AtPair D r) (n+1) (fun _ => True) := by
  rw [treeGoal,rank_formula]
  have e : RowEval D (AlwaysFO L Empty (Unit ⊕ Empty)) Empty.elim = fun _ => True := by
    funext x
    exact propext (iff_true_intro (fun i => i.elim))
  rw [e]

theorem no_tree_goals (low : SingletonBounds K) (r : Bare L TwoRoles) :
    Refutable (treeGoal r) K := by
  obtain ⟨d,p,u⟩ := singleton_tree low r
  refine ⟨d-1,?_⟩
  intro X D mem hit
  rw [tree_goal,Nat.sub_add_cancel p] at hit
  exact u _ _ mem hit

def treeWire (u : Wiring r) (n : ℕ) : Wiring (treeGoal r n) := wireRank u (n+1) wireAlways

def treeLimit (F : GroundFamily K) (low : SingletonBounds K) (u : Wiring r) :=
  refutedNumber F (treeWire u) (no_tree_goals low r) + 1

theorem tree_limit (F : GroundFamily K) (low : SingletonBounds K) (u : Wiring r)
    {D : StructureOn L X} (mem : K X D) :
    ¬ Tree (AtPair D r) (treeLimit F low u) (fun _ => True) :=
  fun h => (refuted_number F (treeWire u) (no_tree_goals low r)).2 _ _ mem
    ((tree_goal D _).mpr h)

end SparseFO
