module
public import SparseFO.DependentSorts

@[expose] public section
open Function
open scoped Classical
namespace SparseFO
variable {X : Type} {E O : X → X → Prop}

structure ForestOrder (O : X → X → Prop) : Prop where
  irrefl : ∀ x, ¬ O x x
  trans : ∀ {x y z}, O x y → O y z → O x z
  chain : ∀ {x y z}, O x z → O y z → O x y ∨ x = y ∨ O y x

def IsMatchingGraph (E : X → X → Prop) :=
  Simple E ∧ ∀ x y z, E x y → E x z → y = z

def ParentOf (O : X → X → Prop) (x y : X) := O x y ∧ ¬ ∃ z, O x z ∧ O z y

abbrev DirectedEnd (E : X → X → Prop) := {p : X × X // p.1 = p.2 ∨ E p.1 p.2}
def Anchor (E : X → X → Prop) (x : X) : DirectedEnd E := ⟨(x,x),.inl rfl⟩
def RootOf (x : DirectedEnd E) := x.val.1
def TipOf (x : DirectedEnd E) := x.val.2
def IsOld (x : DirectedEnd E) := RootOf x = TipOf x

def EndMatch (x y : DirectedEnd E) :=
  ¬ IsOld x ∧ RootOf x = TipOf y ∧ TipOf x = RootOf y

def EndOrder (E O : X → X → Prop) (x y : DirectedEnd E) :=
  IsOld x ∧ (O (RootOf x) (RootOf y) ∨ (RootOf x = RootOf y ∧ ¬ IsOld y))

theorem anchor_root (x : DirectedEnd E) (h : IsOld x) : Anchor E (RootOf x) = x :=
  Subtype.ext (Prod.ext rfl h)

theorem end_matching : IsMatchingGraph (EndMatch (E := E)) := by
  refine ⟨⟨fun _ h => h.1 h.2.1,?_⟩,?_⟩
  · rintro x y ⟨p,q,t⟩
    exact ⟨fun u => p (q.trans (Eq.trans (Eq.symm u) t.symm)),t.symm,q.symm⟩
  rintro x y z ⟨_,a,b⟩ ⟨_,c,d⟩
  exact Subtype.ext (Prod.ext (b.symm.trans d) (a.symm.trans c))

theorem end_forest (E : X → X → Prop) (o : ForestOrder O) : ForestOrder (EndOrder E O) := by
  refine ⟨fun x h => h.2.elim (o.irrefl _) (fun t => t.2 h.1),?_,?_⟩
  · rintro x y z ⟨hx,t⟩ ⟨hy,u⟩
    have g := t.resolve_right fun v => v.2 hy
    refine ⟨hx,.inl ?_⟩
    exact u.elim (o.trans g) fun v => v.1 ▸ g
  rintro x y z ⟨hx,t⟩ ⟨hy,u⟩
  have eq (e : RootOf x = RootOf y) : x = y :=
    (anchor_root x hx).symm.trans ((congrArg (Anchor E) e).trans (anchor_root y hy))
  rcases t with t|⟨t,_⟩ <;> rcases u with u|⟨u,_⟩
  · exact (o.chain t u).imp (fun p => ⟨hx,.inl p⟩) fun h =>
      h.imp eq (fun p => ⟨hy,.inl p⟩)
  · exact .inl ⟨hx,.inl (u.symm ▸ t)⟩
  · exact .inr (.inr ⟨hy,.inl (t.symm ▸ u)⟩)
  exact .inr (.inl (eq (t.trans u.symm)))

theorem end_parent (o : ForestOrder O) (x : X) (y : DirectedEnd E) (h : ¬ IsOld y) :
    ParentOf (EndOrder E O) (Anchor E x) y ↔ x = RootOf y := by
  constructor
  · rintro ⟨⟨_,g|g⟩,no⟩
    · exact (no ⟨Anchor E (RootOf y),⟨rfl,.inl g⟩,rfl,.inr ⟨rfl,h⟩⟩).elim
    exact g.1
  rintro rfl
  refine ⟨⟨rfl,.inr ⟨rfl,h⟩⟩,?_⟩
  rintro ⟨z,⟨_,u⟩,hz,t⟩
  have g := u.resolve_right fun v => v.2 hz
  exact o.irrefl _ (t.elim (o.trans g) fun v => v.1 ▸ g)

theorem end_read (s : Simple E) (o : ForestOrder O) (x y : X) :
    (∃ a b : DirectedEnd E, ParentOf (EndOrder E O) (Anchor E x) a ∧
      ParentOf (EndOrder E O) (Anchor E y) b ∧ EndMatch a b) ↔ E x y := by
  constructor
  · rintro ⟨a,b,p,q,t⟩
    have eq := (end_parent o x a t.1).mp p
    have eq' := (end_parent o y b (end_matching.1.2 _ _ t).1).mp q
    rw [eq,eq',← t.2.2]
    exact a.property.resolve_left t.1
  intro e
  have ne : x ≠ y := fun h => s.1 y (h ▸ e)
  let a : DirectedEnd E := ⟨(x,y),.inr e⟩
  let b : DirectedEnd E := ⟨(y,x),.inr (s.2 _ _ e)⟩
  exact ⟨a,b,(end_parent o x a ne).mpr rfl,(end_parent o y b ne.symm).mpr rfl,ne,rfl,rfl⟩

theorem rectangle_minor (s : Simple E) (n : ℕ) (g : RectangleOf E n) : CliqueMinor E 1 n := by
  obtain ⟨a,b,i,j,t⟩ := g
  have ne (u v) : a u ≠ b v := fun h => s.1 _ (h ▸ t u v)
  refine ⟨fun u x => x = a u ∨ x = b u,a,fun _ => .inl rfl,?_,?_,
    fun u v _ => ⟨_,_,.inl rfl,.inr rfl,t u v⟩⟩
  · rintro u v _ (rfl|rfl) (h|h)
    · exact i h
    · exact (ne _ _ h).elim
    · exact (ne _ _ h.symm).elim
    exact j h
  rintro u _ (rfl|rfl)
  · exact .inl ⟨.inl rfl,rfl⟩
  exact .inr ⟨.inr rfl,_,⟨.inl rfl,rfl⟩,t _ _⟩

end SparseFO
