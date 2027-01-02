module
public import SparseFO.WeakSparsity

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X : Type} {O : X → X → Prop} {h w : ℕ} {x y : X}

def CoreAt (O : X → X → Prop) (h : ℕ) (x : X) :=
  ∃ f : Fin h → X, (∀ i, O x (f i)) ∧ ∀ i j, i < j → O (f i) (f j)

def LastLink (O : X → X → Prop) (U : X → Prop) (x y : X) :=
  O x y ∧ ¬ U y ∧ ¬ ∃ z, U z ∧ O x z ∧ O z y

def ShortOrder (O : X → X → Prop) (U : X → Prop) (x y : X) :=
  (O x y ∧ U y) ∨ LastLink O U x y

theorem core_down (o : ForestOrder O) (p : O x y) (g : CoreAt O h y) : CoreAt O h x := by
  obtain ⟨u,a,b⟩ := g
  exact ⟨u,fun i => o.trans p (a i),b⟩

theorem sorted_points [Fintype X] (o : StrictLine O) :
    ∃ v : Fin (Fintype.card X) → X, ∀ i j, i < j → O (v i) (v j) := by
  obtain ⟨p,a,g,m⟩ := number_line o
  let u := fun x => (⟨p x,m x⟩ : Fin (Fintype.card X))
  let e := Equiv.ofBijective u (Fintype.bijective_iff_injective_and_card u |>.mpr
    ⟨fun _ _ b => a (congrArg Fin.val b),by simp⟩)
  refine ⟨e.symm,fun i j d => g _ _ ?_⟩
  change e (e.symm i) < e (e.symm j)
  simpa using d

theorem link_exclusion (o : ForestOrder O) (h : ℕ) :
    ¬ RectangleOf (LastLink O (CoreAt O h)) (h+2) := by
  rintro ⟨u,v,inj,_,m⟩
  have r : StrictLine (fun i j => O (u i) (u j)) := by
    refine ⟨fun _ => o.irrefl _,fun _ _ _ a b => o.trans a b,?_⟩
    intro i j ne
    exact (o.chain (m i 0).1 (m j 0).1).imp_right (fun t => t.resolve_left (inj.ne ne))
  have q := sorted_points r
  rw [Fintype.card_fin] at q
  obtain ⟨z,g⟩ := q
  apply (m (z 0) 0).2.2
  have c : CoreAt O h (u (z 1)) :=
    ⟨fun i => u (z i.succ.succ),fun i => g 1 _ (by simp [Fin.lt_def]),
      fun i j d => g _ _ (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr d))⟩
  exact ⟨_,c,g 0 1 (by simp),(m _ _).1⟩

theorem highest_point [Finite X] (o : ForestOrder O) {U : X → Prop} (e : ∃ x, U x) :
    ∃ x, U x ∧ ∀ y, U y → ¬ O x y := by
  let _ := Fintype.ofFinite X
  let s := univ.filter U
  have m : s.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,e.choose_spec⟩⟩
  let v := fun x => univ.filter fun y => O y x
  obtain ⟨x,u,h⟩ := exists_max_image s (fun x => (v x).card) m
  refine ⟨x,(mem_filter.mp u).2,?_⟩
  intro y t g
  apply (h y (mem_filter.mpr ⟨mem_univ _,t⟩)).not_gt
  exact card_lt_card ⟨fun _ a => mem_filter.mpr ⟨mem_univ _,o.trans (mem_filter.mp a).2 g⟩,
    fun a => o.irrefl x (mem_filter.mp (a (mem_filter.mpr ⟨mem_univ _,g⟩))).2⟩

theorem short_recovery [Finite X] (o : ForestOrder O) (U : X → Prop) (x y : X) :
    O x y ↔ ShortOrder O U x y ∨ ∃ z, ShortOrder O U x z ∧ ShortOrder O U z y := by
  have sub (a b) (m : ShortOrder O U a b) : O a b := m.elim And.left And.left
  constructor
  · intro p
    by_cases g : U y
    · exact .inl (.inl ⟨p,g⟩)
    by_cases c : ∃ z, U z ∧ O x z ∧ O z y
    · obtain ⟨z,⟨b,d,e⟩,l⟩ := highest_point o c
      exact .inr ⟨z,.inl ⟨d,b⟩,.inr ⟨e,g,fun ⟨_,t,m,n⟩ =>
        l _ ⟨t,o.trans d m,n⟩ m⟩⟩
    exact .inl (.inr ⟨p,g,c⟩)
  exact fun e => e.elim (sub x y) (fun ⟨z,a,b⟩ => o.trans (sub _ _ a) (sub _ _ b))

theorem core_chain (o : ForestOrder O) (e : CoreAt O h x) :
    EmbedOrder (fun i j : Fin h => i < j) O := by
  obtain ⟨u,_,g⟩ := e
  have r (i j) : O (u i) (u j) → i < j := by
    intro p
    rcases lt_trichotomy i j with m|rfl|m
    · exact m
    · exact (o.irrefl _ p).elim
    exact (o.irrefl _ (o.trans p (g _ _ m))).elim
  refine ⟨u,?_,fun i j => ⟨g i j,r i j⟩⟩
  intro i j e
  by_contra ne
  exact (lt_or_gt_of_ne ne).elim (fun a => o.irrefl _ (e ▸ g _ _ a))
    (fun a => o.irrefl _ (e.symm ▸ g _ _ a))

end
end SparseFO
