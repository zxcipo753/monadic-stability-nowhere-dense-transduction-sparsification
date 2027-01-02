module
public import SparseFO.StableCovers
public import SparseFO.WeakSparsity
public import SparseFO.RecursiveReading

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X Y B : Type} {O : X → X → Prop} {E : B → X → X → Prop} {n : ℕ}

abbrev Jack (B : Type) := Unit ⊕ (B ⊕ B)
abbrev Plug (B X : Type) := Jack B × X
def Hub (x : X) : Plug B X := (.inl (),x)

def Connect (E : B → X → X → Prop) : Jack B → Jack B → X → X → Prop
  | .inl _,.inr _ | .inr _,.inl _ => Eq
  | .inr (.inl b),.inr (.inr c) => fun x y => b = c ∧ E b x y
  | .inr (.inr b),.inr (.inl c) => fun x y => c = b ∧ E c y x
  | _,_ => fun _ _ => False

def Network (E : B → X → X → Prop) (a b : Plug B X) := Connect E a.1 b.1 a.2 b.2
def HubOrder (O : X → X → Prop) (a b : Plug B X) :=
  a.1 = Sum.inl () ∧ b.1 = Sum.inl () ∧ O a.2 b.2

theorem network_simple (E : B → X → X → Prop) : Simple (Network E) := by
  constructor
  · rintro ⟨(_|(_|_)),_⟩ <;> exact id
  rintro ⟨(_|(_|_)),_⟩ ⟨(_|(_|_)),_⟩ <;> simp [Network,Connect,eq_comm]

theorem hub_forest (h : ForestOrder O) : ForestOrder (HubOrder (B := B) O) := by
  refine ⟨fun x t => h.irrefl _ t.2.2,fun l r => ⟨l.1,r.2.1,h.trans l.2.2 r.2.2⟩,?_⟩
  intro x y z a b
  rcases h.chain a.2.2 b.2.2 with t|t|t
  · exact .inl ⟨a.1,b.1,t⟩
  · exact .inr (.inl (Prod.ext (a.1.trans b.1.symm) t))
  exact .inr (.inr ⟨b.1,a.1,t⟩)

theorem rect_down {R : X → Y → Prop} {m : ℕ} (le : m ≤ n) (h : RectangleOf R n) :
    RectangleOf R m := by
  obtain ⟨a,b,f,g,t⟩ := h
  have inj : Injective (Fin.castLE le) := fun _ _ e => by have t := congrArg Fin.val e; exact Fin.ext t
  exact ⟨a ∘ Fin.castLE le,b ∘ Fin.castLE le,f.comp inj,g.comp inj,fun i j => t _ _⟩

theorem connect_small (small : ∀ b, ¬ RectangleOf (E b) n) (s t : Jack B) :
    ¬ RectangleOf (Connect E s t) (n+2) := by
  have nope : ¬ RectangleOf (fun _ _ : X => False) (n+2) :=
    fun ⟨_,_,_,_,a⟩ => a 0 0
  have diag : ¬ RectangleOf (@Eq X) (n+2) :=
    fun h => functional_link (id : X → X) (rect_down (by omega) h)
  rcases s with _|b <;> rcases t with _|c
  · exact nope
  · exact diag
  · exact diag
  rcases b with b|b <;> rcases c with c|c
  · exact nope
  · rintro ⟨x,y,f,g,a⟩
    exact small b (rect_down (show n ≤ n+2 by omega) ⟨x,y,f,g,fun i j => (a i j).2⟩)
  · rintro ⟨x,y,f,g,a⟩
    exact small c (rect_down (show n ≤ n+2 by omega) ⟨y,x,g,f,fun i j => (a j i).2⟩)
  exact nope

theorem network_bound (B : Type) [Finite B] (n : ℕ) :
    ∃ m, ∀ (X : Type) (E : B → X → X → Prop), (∀ b, ¬ RectangleOf (E b) n) →
      ¬ RectangleOf (Network E) m := by
  let P : Pattern := ⟨n+2,n+2,fun _ _ => true⟩
  obtain ⟨Q,h⟩ := plain_tags P (Jack B)
  let l := Fin.castLE (le_max_left Q.l Q.r)
  let r := Fin.castLE (le_max_right Q.l Q.r)
  refine ⟨max Q.l Q.r,?_⟩
  rintro X E small ⟨a,b,f,g,u⟩
  obtain ⟨p,s,t,x,y⟩ := h (Prod.fst ∘ a ∘ l) (Prod.fst ∘ b ∘ r)
  let v := a ∘ l ∘ p.val.1
  let w := b ∘ r ∘ p.val.2
  have vl : Injective l := fun _ _ e => by have t := congrArg Fin.val e; exact Fin.ext t
  have wr : Injective r := fun _ _ e => by have t := congrArg Fin.val e; exact Fin.ext t
  have xv (i) : (v i).1 = s := x i
  have yw (j) : (w j).1 = t := y j
  apply connect_small small s t
  refine ⟨Prod.snd ∘ v,Prod.snd ∘ w,?_,?_,?_⟩
  · exact fun i j e => p.property.1.1.injective (vl (f (Prod.ext ((xv i).trans (xv j).symm) e)))
  · exact fun i j e => p.property.1.2.injective (wr (g (Prod.ext ((yw i).trans (yw j).symm) e)))
  intro i j
  rw [← xv i,← yw j]
  exact u _ _

theorem weak_ordered_sparse {G : GraphOrderClass} (h : OrderedHosts G) (m : ℕ)
    (ban : ∀ X E O, G X E O → ¬ RectangleOf E m) : NowhereDense (ForgetOrder G) := by
  let p : Bare OrderedLang TwoRoles := OrdAtom false (.inl ()) (.inr ())
  have b : ∀ X D, FiniteInputs (OrderedClass G) X D → ¬ RectangleOf (AtPair D p) m := by
    rintro X _ ⟨⟨E,O,t,rfl⟩,_⟩
    exact ban X E O t
  intro r
  obtain ⟨k,z⟩ := weak_union (dependent_matrices h.joint) b b r
  refine ⟨k,?_⟩
  rintro X E ⟨O,t⟩
  have eq : PairedEdges (OrderedData E O) p p = E := by
    funext x y
    change (E x y ∨ E y x ∨ E x y ∨ E y x) = E x y
    have e := (h.simple _ _ _ t).2
    exact propext ⟨fun a => by rcases a with a|a|a|a; exact a; exact e _ _ a; exact a; exact e _ _ a,
      Or.inl⟩
  simpa only [eq] using z _ _ ⟨⟨E,O,t,rfl⟩,h.finite _ _ _ t⟩

end
end SparseFO
