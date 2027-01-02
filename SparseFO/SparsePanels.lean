module
public import SparseFO.TypedRanks
public import SparseFO.Predictor

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} {A : Bare L Unit → Prop} {X I J : Type}
  {D : StructureOn L X}

def SmallLink (K : Structures L) (f : Bare L TwoRoles) :=
  ∃ n, ∀ X D, K X D → ¬ RectangleOf (fun x y => Interp D f (AtTwo x y)) n

/-- A finite choice of sorts, unary tests and sparse links. The product
order allows any finite collection of independent choices to be combined. -/
abbrev Panel (K : Structures L) (A : Bare L Unit → Prop) :=
  Finset (Subtype A) × Finset (Bare L Unit) × Finset (Subtype (SmallLink K))

abbrev NumAt {T : Type 1} (s : Finset T) := Fin (Fintype.card ↥s)
def LabelAt {T : Type 1} (s : Finset T) (i : NumAt s) := ((Fintype.equivFin ↥s).symm i).val

theorem label_at {T : Type 1} {s : Finset T} {p : T} (m : p ∈ s) : ∃ i, LabelAt s i = p :=
  ⟨Fintype.equivFin ↥s ⟨p,m⟩,congrArg Subtype.val ((Fintype.equivFin ↥s).symm_apply_apply _)⟩

abbrev Lamps (s : Panel K A) := NumAt s.2.1
abbrev PanelLinks (s : Panel K A) := NumAt s.2.2
abbrev PanelLang (s : Panel K A) (n : ℕ) := (Lamps s × Fin n) ⊕ (PanelLinks s × Fin n × Fin n)
abbrev PanelText (s : Panel K A) (n : ℕ) := Sentence (Lamps s) (PanelLinks s) Empty n

def PanelView (s : Panel K A) : View L (PanelLang s) where
  dom := AnyTest (fun i => (LabelAt s.1 i).val)
  rel _ := Sum.elim (fun z => .subst id (fun _ => z.2) (LabelAt s.2.1 z.1))
    (fun z => .subst id (AtTwo z.2.1 z.2.2) (LabelAt s.2.2 z.1).val)

def PanelBook (s : Panel K A) : Observation L (PanelLang s) (Lamps s) (PanelLinks s) Empty :=
  ⟨PanelView s,fun i => .inl (i,0),fun i => .inr (i,0,1),Empty.elim,Empty.elim,
    .allOf (I := Empty) Empty.elim,0,Fin.elim0,.neg (.ex (.neg (.eq 0 0))),0,0,Empty.elim⟩

def AtPanel (s : Panel K A) (D : StructureOn L X) {n : ℕ} (p : PanelText s n) (a : Fin n → X) :=
  Expressed (ExpansionOf (PanelBook s) D) (VisibleTest (PanelBook s) p) a

abbrev Signal (L : ℕ → Type) (I : Type) :=
  ∀ (X : Type), StructureOn L X → (I → X) → Prop

def OnPanel (K : Structures L) {A : Bare L Unit → Prop} (s : Panel K A) (R : Signal L I) :=
  ∀ (n : ℕ) (f : I → Fin n), ∃ p : PanelText s n, ∀ X D, K X D → ∀ v,
    AtPanel s D p v ↔ R X D (v ∘ f)

def Readable (K : Structures L) (A : Bare L Unit → Prop) (R : Signal L I) :=
  ∀ᶠ s : Panel K A in atTop, OnPanel K s R

def Field (p : Bare L I) : Signal L I := fun _ D => Interp D p

theorem panel_inside {s : Panel K A} {u : Bare L Unit} {h : A u} (m : (⟨u,h⟩ : Subtype A) ∈ s.1)
    {x : X} (e : InsideTag D u x) : InsideTag D (PanelView s).dom x := by
  obtain ⟨i,hi⟩ := label_at m
  apply (any_test _ D (Point x)).mpr
  exact ⟨i,by rw [hi]; exact e⟩

theorem panel_ex (s : Panel K A) (D : StructureOn L X) {n : ℕ} (p : PanelText s (n+1))
    (a : Fin n → X) :
    AtPanel s D (.ex p) a ↔ ∃ x, InsideTag D (PanelView s).dom x ∧ AtPanel s D p (Fin.cons x a) := by
  unfold AtPanel
  simp only [VisibleTest,ExpansionOf,Expressed,Interp,Relative,RealSat,comp_id]
  have emp : (Empty.elim : Empty → Finset X) ∘ (Empty.elim : Empty → Empty) = Empty.elim :=
    funext fun i => i.elim
  have e (u : Unit → X) :
      Sum.elim u a ∘ (Fin.cases (.inl ()) Sum.inr : Fin (n+1) → Unit ⊕ Fin n) =
        Fin.cons (u ()) a := by funext i; cases i using Fin.cases <;> rfl
  simp only [emp,e]
  exact ⟨fun ⟨u,h,t⟩ => ⟨_,h (),t⟩,fun ⟨x,h,t⟩ => ⟨Point x,fun _ => h,t⟩⟩

theorem panel_unary (s : Panel K A) (D : StructureOn L X) {n : ℕ}
    (a : Fin n → X) (i : Lamps s) (j : Fin n) :
    AtPanel s D (.unary i j) a ↔ InsideTag D (LabelAt s.2.1 i) (a j) := by
  have emp : (Empty.elim : Empty → Finset X) ∘ (Empty.elim : Empty → Empty) = Empty.elim :=
    funext fun i => i.elim
  simp only [AtPanel,ExpansionOf,Expressed,PanelBook,VisibleTest,Interp,Relative,PanelView,
    RealSat,Sum.elim_inl,comp_id,emp,InsideTag]
  rfl

theorem panel_binary (s : Panel K A) (D : StructureOn L X) {n : ℕ}
    (a : Fin n → X) (i : PanelLinks s) (j l : Fin n) :
    AtPanel s D (.binary i j l) a ↔
      Interp D (LabelAt s.2.2 i).val (AtTwo (a j) (a l)) := by
  have t : (a ∘ (fun k : Fin 2 => if k = 0 then j else l)) ∘ AtTwo 0 1 =
      AtTwo (a j) (a l) := by funext z; cases z <;> rfl
  have emp : (Empty.elim : Empty → Finset X) ∘ (Empty.elim : Empty → Empty) = Empty.elim :=
    funext fun i => i.elim
  simp only [AtPanel,ExpansionOf,Expressed,PanelBook,VisibleTest,Interp,Relative,PanelView,
    RealSat,Sum.elim_inr,comp_id,emp,t]

end
end SparseFO
