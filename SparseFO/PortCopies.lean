module
public import SparseFO.JointBook

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
/-- Two constant copies supply the old marker and the new element. -/
inductive PortCopy (B : Type) where
  | main
  | left (b : B)
  | right (b : B)
  | marker
  | fresh
  deriving Fintype

variable {B Y : Type}

def onPort : PortCopy B → Y → Option (Vertex B Y)
  | .main,y => some (.base y)
  | .left b,y => some (.left b y)
  | .right b,y => some (.right b y)
  | .marker,_ => some .marker
  | .fresh,_ => none

theorem port_surj (d : Y) (y : Option (Vertex B Y)) : ∃ t z, onPort t z = y := by
  cases y with
  | none => exact ⟨.fresh,d,rfl⟩
  | some y =>
    cases y with
    | base z => exact ⟨.main,z,rfl⟩
    | left b z => exact ⟨.left b,z,rfl⟩
    | right b z => exact ⟨.right b,z,rfl⟩
    | marker => exact ⟨.marker,d,rfl⟩

theorem main_of_real {t : PortCopy B} {z x : Y} (h : onPort t z = some (.base x)) :
    t = .main := by
  cases t <;> simp_all [onPort]

variable {Ω : Type 1} {L T : ℕ → Type} {X : Ω → Type} {I A U V R : Type}
  [DecidableEq I] [Finite A] {F : Description L I A U B}
  {D : ∀ o, StructureOn L (Option (X o))} {H : ∀ o, StructureOn T (oldNodes F D o)}

theorem port_same (c d : PortCopy B) :
    FamilyTest H (fun _ (v : TwoRoles → _) => onPort c (v (.inl ())) = onPort d (v (.inr ()))) := by
  cases c <;> cases d <;> simp only [onPort,Option.some.injEq,Vertex.base.injEq,
    Vertex.left.injEq,Vertex.right.injEq,reduceCtorEq] <;>
    first | exact ft_const H _ | exact ft_eq H _ _ | exact ft_and (ft_const H _) (ft_eq H _ _)

theorem port_link (names : NamesBook F.book (oldData D) H)
    (c d : PortCopy B) (i j : V) :
    FamilyTest H (fun o (v : V → _) => ∃ y z, onPort c (v i) = some y ∧
      onPort d (v j) = some z ∧ Edge (LocalFacts F (oldData D o)) y z) := by
  have pair (b : B) (u w : V) : FamilyTest H (fun o v =>
      (LocalFacts F (oldData D o)).binary b (v u) (v w)) := by
    apply ft_congr (ft_pre (names (PairExpr F b)) (AtTwo u w))
    intro o v
    rw [show v ∘ AtTwo u w = AtTwo (v u) (v w) by funext z; cases z <;> rfl]
    exact Iff.rfl
  cases c <;> cases d <;> simp only [onPort,Option.some.injEq,reduceCtorEq,false_and,
    exists_false,exists_eq_left',exists_and_left,Edge] <;>
    try first | exact ft_const H _ | exact ft_eq H _ _
  · exact ft_and (ft_const H _) (pair _ i j)
  exact ft_and (ft_const H _) (pair _ j i)

theorem port_cut {H : ∀ o, StructureOn QuotientLang (oldNodes F D o)}
    (cuts : ReadsCuts F D H) {n : ℕ} (r : L n) (J : Finset (Fin n))
    (t : Fin (Fintype.card (OldPosition J)) → PortCopy B) :
    FamilyTest H (fun o (v : Fin (Fintype.card (OldPosition J)) → _) =>
      ∃ w, (∀ i, onPort (t (cutIndex J i)) (v (cutIndex J i)) =
        some (LocalPoint F (oldData D o) (w i))) ∧ D o n r (spliceTuple J w)) := by
  by_cases b : ∀ i, t (cutIndex J i) = .main
  · apply ft_congr (ft_pre (cuts n r J) (cutIndex J))
    intro o v
    simp only [comp_apply,b,onPort,LocalPoint,Option.some.injEq,Vertex.base.injEq]
  apply ft_congr (ft_const H False)
  intro o v
  exact iff_of_false id fun ⟨_,s,_⟩ => b fun i => main_of_real (s i)

end
end SparseFO
