module
public import SparseFO.CoreTests

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X Y I : Type} {O : X → X → Prop} {R : Y → Y → Prop} {T : I → I → Prop}

def FirstDifference (T : I → I → Prop) (O : X → X → Prop) (a b : I → X) :=
  ∃ i, O (a i) (b i) ∧ ∀ j, T j i → a j = b j

theorem difference_line [Finite I] (t : StrictLine T) (o : StrictLine O) :
    StrictLine (FirstDifference T O) := by
  refine ⟨fun _ ⟨_,g,_⟩ => o.1 _ g,?_,?_⟩
  · rintro a b c ⟨i,p,g⟩ ⟨j,q,h⟩
    by_cases e : i = j
    · subst j
      exact ⟨i,o.2.1 _ _ _ p q,fun z f => (g z f).trans (h z f)⟩
    rcases t.2.2 i j e with l|l
    · exact ⟨i,by rw [← h i l]; exact p,fun z f => (g z f).trans (h z (t.2.1 _ _ _ f l))⟩
    exact ⟨j,by rw [g j l]; exact q,fun z f => (g z (t.2.1 _ _ _ f l)).trans (h z f)⟩
  intro a b ne
  have f : ForestOrder (flip T) :=
    ⟨t.1,fun l r => t.2.1 _ _ _ r l,fun {x y _} _ _ => by
      by_cases e : x = y
      · exact .inr (.inl e)
      exact (t.2.2 _ _ e).symm.imp id Or.inr⟩
  obtain ⟨i,g,v⟩ := highest_point f (U := fun i => a i ≠ b i)
    (by by_contra! q; exact ne (funext q))
  have r (j) (l : T j i) : a j = b j := by by_contra n; exact v j n l
  exact (o.2.2 _ _ g).imp (fun d => ⟨i,d,r⟩) (fun d => ⟨i,d,fun j l => (r j l).symm⟩)

def Prioritize (O : X → X → Prop) (R : Y → Y → Prop) (a b : X × Y) :=
  O a.1 b.1 ∨ a.1 = b.1 ∧ R a.2 b.2

theorem prioritize_line (o : StrictLine O) (r : StrictLine R) : StrictLine (Prioritize O R) := by
  refine ⟨fun _ e => e.elim (o.1 _) (fun l => r.1 _ l.2),?_,?_⟩
  · rintro x y z (p|⟨p,q⟩) (g|⟨g,u⟩)
    · exact .inl (o.2.1 _ _ _ p g)
    · exact .inl (by rw [← g]; exact p)
    · exact .inl (by rw [p]; exact g)
    exact .inr ⟨p.trans g,r.2.1 _ _ _ q u⟩
  intro x y ne
  by_cases e : x.1 = y.1
  · exact (r.2.2 _ _ (fun g => ne (Prod.ext e g))).imp
      (fun t => .inr ⟨e,t⟩) (fun t => .inr ⟨e.symm,t⟩)
  exact (o.2.2 _ _ e).imp Or.inl Or.inl

theorem line_tie (o : StrictLine O) (x y : X) : (¬ O x y ∧ ¬ O y x) ↔ x = y :=
  ⟨fun p => by by_contra e; exact (o.2.2 _ _ e).elim p.1 p.2,
   by rintro rfl; exact ⟨o.1 _,o.1 _⟩⟩

def BitBefore (p q : Prop) := ¬ p ∧ q

theorem bit_line : StrictLine BitBefore := by
  unfold StrictLine BitBefore
  exact ⟨fun _ p => p.1 p.2,fun _ _ _ p q => ⟨p.1,q.2⟩,fun p q ne => by
    by_cases h : p
    · exact .inr ⟨fun t => ne (propext (iff_of_true h t)),h⟩
    exact .inl ⟨h,by by_contra u; exact ne (propext (iff_of_false h u))⟩⟩

theorem strict_lt_line [LinearOrder X] : StrictLine (fun x y : X => x < y) :=
  ⟨lt_irrefl,fun _ _ _ => lt_trans,fun _ _ => lt_or_gt_of_ne⟩

variable {L : ℕ → Type} {V : Type}
def SomeQuery [Finite I] (a : I → Bare L V) : Bare L V := .neg (.allOf (fun i => .neg (a i)))

theorem some_query [Finite I] (D : StructureOn L X) (v : V → X) (a : I → Bare L V) :
    Interp D (SomeQuery a) v ↔ ∃ i, Interp D (a i) v := by
  simp only [Interp,SomeQuery,RealSat,not_forall,not_not]

def RowLine (D : StructureOn L X) (p : Bare L TwoRoles) (U : Set X)
    (S : Finset (RowQuery L)) :=
  ∃ (Y : Type) (R : Y → Y → Prop) (f : X → Y), StrictLine R ∧
    (∀ x y, AtPair D p x y ↔ R (f x) (f y)) ∧
    ∀ x y, f x = f y → Matching D U S x y

end
end SparseFO
