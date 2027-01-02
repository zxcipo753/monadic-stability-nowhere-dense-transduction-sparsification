module
public import SparseFO.TreeCores

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} {O : X → X → Prop} {h w : ℕ} {x y : X}

def Roof (O : X → X → Prop) (h : ℕ) (x : X) :=
  CoreAt O h x ∧ ∀ y, CoreAt O h y → ¬ O x y

theorem shared_top (o : ForestOrder O) {z : X} (a : x = z ∨ O x z) (b : y = z ∨ O y z) :
    O x y ∨ x = y ∨ O y x := by
  rcases a with rfl|p
  · exact .inr (b.imp_left Eq.symm)
  rcases b with rfl|q
  · exact .inl p
  exact o.chain p q

theorem parallel_roofs (o : ForestOrder O)
    (a : Fin w → X) (inj : Injective a) (g : ∀ i, Roof O h (a i)) :
    EmbedOrder (ParallelChains w h) O := by
  choose u f t using fun i => (g i).1
  have same (i j k l) (p : u i k = u j l ∨ O (u i k) (u j l)) : i = j := by
    have e : O (a i) (u j l) := p.elim (fun z => z ▸ f i k) (o.trans (f i k))
    rcases o.chain e (f j l) with z|z|z
    · exact ((g i).2 _ (g j).1 z).elim
    · exact inj z
    exact ((g j).2 _ (g i).1 z).elim
  refine ⟨fun z => u z.1 z.2,?_,?_⟩
  · rintro ⟨i,k⟩ ⟨j,l⟩ e
    have eq := same i j k l (.inl e)
    subst j
    have z : k = l := by
      by_contra ne
      change u i k = u i l at e
      exact (lt_or_gt_of_ne ne).elim (fun d => o.irrefl _ (e ▸ t i k l d))
        (fun d => o.irrefl _ (e.symm ▸ t i l k d))
    rw [z]
  rintro ⟨i,k⟩ ⟨j,l⟩
  change i = j ∧ k < l ↔ O (u i k) (u j l)
  constructor
  · rintro ⟨rfl,e⟩; exact t i k l e
  intro p
  have eq := same _ _ _ _ (.inr p)
  subst j
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy k l with d|rfl|d
  · exact d
  · exact (o.irrefl _ p).elim
  exact (o.irrefl _ (o.trans p (t i l k d))).elim

def ChainColors (O : X → X → Prop) (h : ℕ) (c : X → Fin (w+1)) :=
  ∀ x y, CoreAt O h x → CoreAt O h y → c x = c y → O x y ∨ x = y ∨ O y x

theorem color_core [Finite X] (o : ForestOrder O) (no : ¬ EmbedOrder (ParallelChains w h) O) :
    ∃ c : X → Fin (w+1), ChainColors O h c := by
  let R := {x | Roof O h x}
  let _ := Fintype.ofFinite ↥R
  have bd : Fintype.card ↥R < w := by
    by_contra! e
    let f := (Fintype.equivFin ↥R).symm ∘ Fin.castLE e
    exact no (parallel_roofs o (fun i => (f i).val) (Subtype.val_injective.comp
      ((Fintype.equivFin ↥R).symm.injective.comp (Fin.castLE_injective e)))
        (fun i => (f i).property))
  have cover (x : X) (m : CoreAt O h x) : ∃ z : ↥R, x = z.val ∨ O x z.val := by
    obtain ⟨y,⟨g,l⟩,b⟩ := highest_point o (U := fun y => CoreAt O h y ∧ (x = y ∨ O x y))
      ⟨x,m,.inl rfl⟩
    have r : Roof O h y := ⟨g,fun z q u =>
      b z ⟨q,.inr (l.elim (fun e => by rw [e]; exact u) (fun t => o.trans t u))⟩ u⟩
    exact ⟨⟨y,r⟩,l⟩
  let a := fun x (m : CoreAt O h x) => (cover x m).choose
  let n := bd.le.trans (Nat.le_succ _)
  let f := fun x => if m : CoreAt O h x then Fin.castLE n (Fintype.equivFin ↥R (a x m)) else 0
  refine ⟨f,?_⟩
  intro x y u v q
  simp only [f,u,v,↓reduceDIte] at q
  have eq := (Fintype.equivFin ↥R).injective (Fin.castLE_injective n q)
  apply shared_top o (z := (a x u).val) (cover x u).choose_spec
  rw [eq]; exact (cover y v).choose_spec

def ColoredLine (O : X → X → Prop) (c : X → Fin (w+1)) (x y : X) :=
  c x < c y ∨ c x = c y ∧ O x y

theorem core_line (o : ForestOrder O) {c : X → Fin (w+1)} (g : ChainColors O h c) :
    StrictLine (fun x y : {x | CoreAt O h x} => ColoredLine O c x.val y.val) := by
  refine ⟨fun x e => e.elim (lt_irrefl _) (fun p => o.irrefl _ p.2),?_,?_⟩
  · rintro x y z (l|⟨l,r⟩) (m|⟨m,t⟩)
    · exact .inl (lt_trans l m)
    · exact .inl (lt_of_lt_of_eq l m)
    · exact .inl (lt_of_eq_of_lt l m)
    exact .inr ⟨l.trans m,o.trans r t⟩
  intro x y ne
  rcases lt_trichotomy (c x.val) (c y.val) with l|l|l
  · exact .inl (.inl l)
  · rcases g _ _ x.property y.property l with p|p|p
    · exact .inl (.inr ⟨l,p⟩)
    · exact (ne (Subtype.ext p)).elim
    exact .inr (.inr ⟨l.symm,p⟩)
  exact .inr (.inl l)

end
end SparseFO
