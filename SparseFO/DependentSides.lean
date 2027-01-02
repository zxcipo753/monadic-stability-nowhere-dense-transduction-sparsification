module
public import SparseFO.SubcubicOrders
public import SparseFO.Joint

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

def IdentityTests (L : ℕ → Type) : CodeTests L L Unit :=
  ⟨.eq (.inl ()) (.inr ()),fun _ r => .atom r (fun i => (i,()))⟩

def IdentityCodes (L : ℕ → Type) : SortCodes L L Unit :=
  ⟨IdentityTests L,IdentityTests L,.eq (.inl ()) (.inr ())⟩

variable {L : ℕ → Type} {X : Type} {D : StructureOn L X} {M A B : Set X}
  {x y : X} {k : ℕ}

theorem identity_codes (D : StructureOn L X) :
    Presents (IdentityCodes L) D D (fun u => u ()) id := by
  have e : RealizesCodes (IdentityTests L) D D (fun u => u ()) :=
    ⟨fun x => ⟨Point x,rfl⟩,fun _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  exact ⟨e,e,fun _ _ => Iff.rfl⟩

theorem dependent_sides (el : ElementaryBase D M) (low : TupleOmission D)
    (fs : FinSatOver D M (Point x) (Point y)) :
    ∃ B A, MaxSides D M B A ∧ x ∈ B ∧ y ∈ A ∧ ∀ z, z ∈ B ∪ A := by
  have s : SetFS D M {x} {y} := by
    intro I J _ _ u v h g
    rw [show u = Point x ∘ (fun _ => ()) from funext fun i => h i,
        show v = Point y ∘ (fun _ => ()) from funext fun j => g j]
    exact fs_restrict fs
  obtain ⟨B,A,u,v,g⟩ := maximal_sides s
  exact ⟨B,A,g,u rfl,v rfl,fun z => maximal_split g (real_split (identity_codes D) low el z)⟩

def PairedEdges (D : StructureOn L X) (f g : Bare L TwoRoles) (x y : X) :=
  AtPair D f x y ∨ AtPair D f y x ∨ AtPair D g x y ∨ AtPair D g y x

theorem edge_same_side (el : ElementaryBase D M) (h : MaxSides D M B A)
    (cover : ∀ z, z ∈ B ∪ A) {f g : Bare L TwoRoles} {l : ℕ}
    (small : ¬ RectangleOf (AtPair D f) k) (other : ¬ RectangleOf (AtPair D g) l)
    (u : x ∉ M) (v : y ∉ M) (e : PairedEdges D f g x y) : x ∈ B ↔ y ∈ B := by
  have one {z w : X} {d : Bare L TwoRoles} {n : ℕ}
      (p : z ∉ M) (q : w ∉ M) (m : AtPair D d z w) (a : ¬ RectangleOf (AtPair D d) n) :
      z ∈ B ↔ w ∈ B := by
    rcases pair_side el h (cover z) (cover w) m a with t|t
    · exact iff_of_true (t (.inl ())) (t (.inr ()))
    rw [← common_base el h] at p q
    exact iff_of_false (fun b => p ⟨b,t (.inl ())⟩) (fun b => q ⟨b,t (.inr ())⟩)
  rcases e with a|a|a|a
  · exact one u v a small
  · exact (one v u a small).symm
  · exact one u v a other
  exact (one v u a other).symm

end
end SparseFO
