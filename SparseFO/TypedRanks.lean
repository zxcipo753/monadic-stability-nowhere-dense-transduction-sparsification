module
public import SparseFO.MixedRank
import all SparseFO.Role
public import SparseFO.FullRank
public import SparseFO.JointExpansion
public import SparseFO.QuotientTests

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {I X : Type} [Fintype I] [DecidableEq I] {K : Structures L}

/-- Tests have all ambient assignments as parameters. Only objects in
the indicated sort count as leaves of a row tree. -/
def InsideTag (D : StructureOn L X) (u : Bare L Unit) (x : X) :=
  Interp D u (Point x)

def InRoles (D : StructureOn L X) (u : I → Bare L Unit) (x : I → X) :=
  ∀ i, InsideTag D (u i) (x i)

def TypedRank (D : StructureOn L X) (u : I → Bare L Unit) (R : Bare L I) (d : I → ℕ) :=
  ∀ i, ¬ Tree (fun w y => Interp D R (update y i w)) (d i+1) (InsideTag D (u i))

theorem uniform_role_height (low : SingletonBounds K) (R : Bare L I) (i : I) :
    ∃ n, ∀ X D, K X D → ¬ Ladder (fun w y => Interp D R (update y i w)) n := by
  let e := Fintype.equivFin I
  let g : I → Empty ⊕ (Fin 1 ⊕ Fin (Fintype.card I)) :=
    fun j => if j = i then .inr (.inl 0) else .inr (.inr (e j))
  obtain ⟨n,t⟩ := tuple_bound_all low (.subst id g R)
  refine ⟨n,?_⟩
  rintro X D m ⟨a,b,h⟩
  apply t X D m Empty.elim Empty.elim
  refine ⟨fun j _ => a j,fun j => b j ∘ e.symm,fun j k => ?_⟩
  have eq : Sum.elim Empty.elim (Sum.elim (fun _ : Fin 1 => a j) (b k ∘ e.symm)) ∘ g =
      update (b k) i (a j) := by
    funext l
    by_cases u : l = i <;> simp [g,u]
  simp only [ParamTest,RealSat,comp_id,eq]
  exact h j k

theorem all_role_heights (low : SingletonBounds K) (R : Bare L I) :
    ∃ l, 1 ≤ l ∧ ∀ X D, K X D → ∀ i, ¬ Ladder (fun w y => Interp D R (update y i w)) (l+1) := by
  choose n t using uniform_role_height low R
  exact ⟨univ.sup n + 1,by omega,fun _ _ m i bad =>
    t i _ _ m (truncate_ladder ((le_sup (f := n) (mem_univ i)).trans (by omega)) bad)⟩

theorem all_role_ranks (low : SingletonBounds K) (u : I → Bare L Unit) (R : Bare L I) :
    ∃ d, ∀ X D, K X D → TypedRank D u R d := by
  obtain ⟨l,_,h⟩ := all_role_heights low R
  obtain ⟨d,t⟩ := rank_from_ladders (l+1)
  refine ⟨fun _ => d,?_⟩
  intro X D m i tree
  obtain ⟨_,e,_⟩ := tree
  exact t _ _ _ (h _ _ m i) (tree_mono e (fun _ _ => trivial))

/-- It suffices to translate the tests which actually split a node.
Rows and tests need not have total lifts to the new object space. -/
theorem carry_split {A B C E : Type} {R : A → B → Prop} {Q : C → E → Prop}
    {S : A → Prop} {T : C → Prop} {d : ℕ} (link : A → C → Prop)
    (pick : ∀ x, S x → ∃ y, T y ∧ link x y)
    (test : ∀ b, (∃ x, S x ∧ R x b) → ∃ e, ∀ x y, S x → link x y → (Q y e ↔ R x b))
    (tree : Tree R d S) : Tree Q d T := by
  induction d generalizing S T with
  | zero =>
    obtain ⟨x,h⟩ := tree
    obtain ⟨y,k,_⟩ := pick _ h
    exact ⟨y,k⟩
  | succ d ih =>
    obtain ⟨b,l,r⟩ := tree
    obtain ⟨e,h⟩ := test b (tree_witness l)
    refine ⟨e,ih ?_ ?_ l,ih ?_ ?_ r⟩
    · rintro x ⟨a,t⟩
      obtain ⟨y,c,f⟩ := pick _ a
      exact ⟨y,⟨c,(h x y a f).mpr t⟩,f⟩
    · rintro z ⟨x,⟨a,_⟩,u⟩
      obtain ⟨w,g⟩ := test z ⟨x,a,u⟩
      exact ⟨w,fun i j t => g i j t.1⟩
    · rintro x ⟨a,t⟩
      obtain ⟨y,c,f⟩ := pick _ a
      exact ⟨y,⟨c,mt (h x y a f).mp t⟩,f⟩
    rintro z ⟨x,⟨a,_⟩,u⟩
    obtain ⟨w,g⟩ := test z ⟨x,a,u⟩
    exact ⟨w,fun i j t => g i j t.1⟩

end
end SparseFO

