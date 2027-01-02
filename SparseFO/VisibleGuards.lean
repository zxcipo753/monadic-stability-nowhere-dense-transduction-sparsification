module
public import SparseFO.ExceptionRoles
public import SparseFO.MinorTests

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L T V : ℕ → Type} {U B I X Y : Type} {K : Structures L}
  {D : StructureOn L X} {o : Observation L T U B I}

def AnyTest {J : Type} [Finite J] (q : J → Bare V I) : Bare V I :=
  .neg (.allOf fun j => .neg (q j))

theorem any_test {J : Type} [Finite J] (q : J → Bare V I)
    (E : StructureOn V Y) (v : I → Y) :
    Interp E (AnyTest q) v ↔ ∃ j, Interp E (q j) v := by
  change (¬ ∀ j, ¬ Interp E (q j) v) ↔ _
  simp

variable [Fintype I] [DecidableEq I] {s : Finset (ExceptionCode K I)}

abbrev MergedRoles (e : ExceptionCode K I) := Unit ⊕ ↥(OtherRoles e)

/-- Visible data after taking the union. Each child has its own language
and its own domain restriction. The two links are binary symbols. -/
structure GuardKit (V T : ℕ → Type) (s : Finset (ExceptionCode K I)) where
  parent : View V T
  child : ↥s → ℕ → Type
  sub : ∀ e, View V (child e)
  read : ∀ e, Bare (child e) (MergedRoles e.val)
  left : ↥s → V 2
  right : ↥s → V 2

variable (k : GuardKit V T s) (E : StructureOn V Y)

def Ports (e : ↥s) : Bare V (Unit ⊕ I) :=
  .conj (.atom (k.left e) (fun j => if j = 0 then .inl () else .inr e.val.val.1))
    (.atom (k.right e) (fun j => if j = 0 then .inl () else .inr e.val.val.2.1))

def Calls (e : ↥s) : Bare V I :=
  .ex (.conj (Ports k e) (.subst id (Sum.map id Subtype.val) (Relative (k.sub e) (k.read e))))

def VisibleGuard (Q : Bare T I) : Bare V I :=
  AnyTest (fun b : Bool => if b then AnyTest (Calls k) else
    .conj (.neg (AnyTest fun e => .ex (Ports k e))) (Relative k.parent Q))

def PortLinks (e : ↥s) (y : Y) (v : I → Y) :=
  E 2 (k.left e) (fun j => if j = 0 then y else v e.val.val.1) ∧
  E 2 (k.right e) (fun j => if j = 0 then y else v e.val.val.2.1)

theorem ports_read (e : ↥s) (y : Unit → Y) (v : I → Y) :
    Interp E (Ports k e) (Sum.elim y v) ↔ PortLinks k E e (y ()) v := by
  simp only [Interp,Ports,RealSat,PortLinks,comp_def,apply_ite,Sum.elim_inl,Sum.elim_inr]

def SubValue (e : ↥s) (y : Y) (v : ↥(OtherRoles e.val) → Y) :=
  Interp E (Relative (k.sub e) (k.read e)) (Sum.elim (Point y) v)

theorem call_read (e : ↥s) (v : I → Y) :
    Interp E (Calls k e) v ↔
    ∃ y, PortLinks k E e y v ∧ SubValue k E e y (fun j => v j) := by
  have aux (u : Unit → Y) :
      Interp E (.subst id (Sum.map id Subtype.val) (Relative (k.sub e) (k.read e)))
        (Sum.elim u v) ↔ SubValue k E e (u ()) (fun j => v j) := by
    have eq : Sum.elim u v ∘ (Sum.map id Subtype.val : MergedRoles e.val → Unit ⊕ I) =
        Sum.elim (Point (u ())) (fun j : ↥(OtherRoles e.val) => v j) := by funext i; cases i <;> rfl
    simp only [Interp,RealSat,comp_id,eq,SubValue]
  constructor
  · rintro ⟨u,h,t⟩
    exact ⟨_,(ports_read k E e u v).mp h,(aux u).mp t⟩
  rintro ⟨y,h,t⟩
  exact ⟨Point y,(ports_read k E e _ v).mpr h,(aux _).mpr t⟩

theorem visible_guard (Q : Bare T I) (v : I → Y) :
    Interp E (VisibleGuard k Q) v ↔
      ((¬ ∃ e y, PortLinks k E e y v) ∧ Interp E (Relative k.parent Q) v) ∨
        ∃ e y, PortLinks k E e y v ∧ SubValue k E e y (fun j => v j) := by
  rw [VisibleGuard,any_test,Bool.exists_bool]
  apply or_congr
  · apply and_congr _ Iff.rfl
    apply not_congr
    apply (any_test (fun e => .ex (Ports k e)) E v).trans
    refine exists_congr fun e => ?_
    exact ⟨fun ⟨u,h⟩ => ⟨_,(ports_read k E e u v).mp h⟩,
      fun ⟨y,h⟩ => ⟨Point y,(ports_read k E e _ v).mpr h⟩⟩
  exact (any_test (Calls k) E v).trans (exists_congr fun e => call_read k E e v)

end
end SparseFO
