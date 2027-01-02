module
public import SparseFO.FiberParameters

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X Y P V : Type} {c n w h : ℕ} {F : X → X → Prop}
  {E O : Y → Y → Prop} {R : FiberReader P c}

abbrev ChoiceMarks (c : ℕ) := Bool × Fin c

def ChosenMarks [Finite Y] (d : FiberData R F E O n) (s : X → Fin n) :
    ChoiceMarks c → Finset Y :=
  fun b => (Set.toFinite {z | ∃ x, (if b.1 then d.row x (s x) else d.center x) = (b.2,z)}).toFinset

def HostInstance (f : HostTest P) (x y : V) : RealFO (CoreLang P w) (ChoiceMarks c) V :=
  .subst Empty.elim (AtTwo x y) (NameColors (fun p => .inl (some p)) f)

def SelectedRow (R : FiberReader P c) (i j : Fin c) (x y : V) :
    RealFO (CoreLang P w) (ChoiceMarks c) V :=
  .conj (.mark (true,j) y) (HostInstance (R.owner i j) x y)

def KeyBefore (D : StructureOn (CoreLang P w) Y) (p : Bare (CoreLang P w) TwoRoles)
    (u v : Fin c × Y) := u.1 < v.1 ∨ u.1 = v.1 ∧ AtPair D p u.2 v.2

def KeyFormula (p : Bare (CoreLang P w) TwoRoles) (i j : Fin c) (x y : V) :
    RealFO (CoreLang P w) (ChoiceMarks c) V :=
  if i < j then .eq x x else if i = j then .subst Empty.elim (AtTwo x y) p else .neg (.eq x x)

def CompareChosen (R : FiberReader P c) (p : Bare (CoreLang P w) TwoRoles)
    (i j : Fin c) (x y : V) : RealFO (CoreLang P w) (ChoiceMarks c) V :=
  let a : Bool ⊕ V := .inl false
  let b : Bool ⊕ V := .inl true
  .neg (.allOf fun u : Fin c × Fin c => .neg (.ex (.conj
    (SelectedRow R i u.1 (.inr x) a) (.conj (SelectedRow R j u.2 (.inr y) b)
      (KeyFormula p u.1 u.2 a b)))))

def ReadOrderedBase (R : FiberReader P c) (p : Bare (CoreLang P w) TwoRoles) :
    CopyScheme (CoreLang P w) OrderedLang (ChoiceMarks c) c where
  domain i := .mark (false,i) ()
  rel _ b a := if b.1 then CompareChosen R p (a b.2.1) (a b.2.2) b.2.1 b.2.2
    else HostInstance (R.edge (a b.2.1) (a b.2.2)) b.2.1 b.2.2

variable [Finite Y] (d : FiberData R F E O n) (s : X → Fin n)
  (h : ℕ) (b : Y → Fin (w+1))

def ChosenSat (p : RealFO (CoreLang P w) (ChoiceMarks c) V) (v : V → Y) :=
  RealSat (CoreData E O h b d.marks) p (ChosenMarks d s) v

theorem host_instance (p : HostTest P) (x y : V) (v : V → Y) :
    ChosenSat d s h b (HostInstance p x y) v ↔ HostEval p E O d.marks (v x) (v y) := by
  have a : ChosenMarks d s ∘ (Empty.elim : Empty → ChoiceMarks c) = Empty.elim :=
    funext fun i => i.elim
  have e : v ∘ AtTwo x y = AtTwo (v x) (v y) := by funext i; cases i <;> rfl
  rw [ChosenSat,HostInstance,RealSat,a,e]
  exact name_colors (OrderedData E O) (CoreMarks O h b d.marks)
    (fun p => .inl (some p)) p _

theorem selected_row (x : X) (j : Fin c) (u z : V) (v : V → Y) (a : v u = (d.center x).2) :
    ChosenSat d s h b (SelectedRow R (d.center x).1 j u z) v ↔ d.row x (s x) = (j,v z) := by
  have sel : v z ∈ ChosenMarks d s (true,j) ↔ ∃ y, d.row y (s y) = (j,v z) :=
    Set.Finite.mem_toFinset _
  refine (and_congr sel (host_instance d s h b _ u z v)).trans ?_
  rw [a]
  have step (y) (e : d.row y (s y) = (j,v z)) :
      HostEval (R.owner (d.center x).1 j) E O d.marks (d.center x).2 (v z) ↔ x = y := by
    have t := d.owns x y (s y)
    rw [e] at t
    exact t
  exact ⟨fun ⟨⟨y,e⟩,t⟩ => by rw [(step y e).mp t]; exact e,
    fun e => ⟨⟨x,e⟩,(step x e).mpr rfl⟩⟩

theorem key_formula (p : Bare (CoreLang P w) TwoRoles) (i j : Fin c) (x y : V) (v : V → Y) :
    ChosenSat d s h b (KeyFormula p i j x y) v ↔
      KeyBefore (CoreData E O h b d.marks) p (i,v x) (j,v y) := by
  simp only [ChosenSat,KeyFormula,KeyBefore]
  split
  · rename_i e; exact iff_of_true rfl (.inl e)
  rename_i e
  split
  · rename_i u
    rw [or_iff_right e,and_iff_right u,RealSat,
      show v ∘ AtTwo x y = AtTwo (v x) (v y) by funext i; cases i <;> rfl,
      show ChosenMarks d s ∘ (Empty.elim : Empty → ChoiceMarks c) = fun _ => ∅ from funext fun i => i.elim]
    rfl
  rename_i u
  exact iff_of_false (fun t => t rfl) (fun t => u (t.resolve_left e).1)

end
end SparseFO
