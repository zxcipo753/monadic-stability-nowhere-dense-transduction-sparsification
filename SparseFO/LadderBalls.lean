module
public import SparseFO.DistantRows
public import SparseFO.Thinning
public import SparseFO.Trapping

@[expose] public section
open Filter Finset Function
open scoped Classical
namespace SparseFO

variable {X U V N : Type} {E : X → X → Prop} {a b : ℕ → X} {r : ℕ}
  {u : Ultrafilter ℕ} {D : Facts U V N X} {p : Sentence U V N 2}

def ProbeAt (D : Facts U V N X) (p : Sentence U V N 2) (x y : X) :=
  Sat D p (Fin.cons x (Fin.cons y Fin.elim0))

theorem escape_rows {R : X → X → Prop} (h : ∀ i j, R (a i) (b j) ↔ i ≤ j)
    (top : (u : Filter ℕ) ≤ atTop) (F : Finset X) :
    Mean u fun i => a i ∉ F ∧ b i ∉ F := by
  have diff (f : ℕ → X) (inj : Injective f) (x) : ¬ Mean u (fun i => f i = x) := by
    intro yes
    obtain ⟨i,e⟩ := Eventually.exists yes
    obtain ⟨j,v,g⟩ := (Eventually.and yes ((eventually_gt_atTop i).filter_mono top)).exists
    exact g.ne (inj (e.trans v.symm))
  have ia : Injective a := by
    intro i j e
    exact le_antisymm ((h i j).mp (by rw [e]; exact (h j j).mpr le_rfl))
      ((h j i).mp (by rw [← e]; exact (h i i).mpr le_rfl))
  have ib : Injective b := by
    intro i j e
    exact le_antisymm ((h i j).mp (by rw [← e]; exact (h i i).mpr le_rfl))
      ((h j i).mp (by rw [e]; exact (h j j).mpr le_rfl))
  exact Eventually.and (avoid_finite (diff a ia) F) (avoid_finite (diff b ib) F)

theorem remote_ladder (top : (u : Filter ℕ) ≤ atTop) (sym : Simple E) (F : Finset X)
    (away : Mean u fun i => a i ∉ F ∧ b i ∉ F)
    (none : ∀ y, ¬ Mean u fun i => Within E (· ∉ F) (a i) (r+r) y)
    (k : ℕ) :
    ∃ f g : Fin k → ℕ, (∀ i j, f i ≤ g j ↔ i ≤ j) ∧
      Remote E F r (Set.range (a ∘ f)) (Set.range (b ∘ g)) := by
  let near := fun i j => Within E (· ∉ F) (a i) r (b j)
  have first : Mean u fun i => ¬ Mean u (near i) := by
    apply (mean_neg _ _).mpr
    intro e
    obtain ⟨i,hi⟩ := Eventually.exists e
    apply none (a i)
    apply Eventually.mono e
    intro j hj
    obtain ⟨t,p,q⟩ := (Eventually.and hj hi).exists
    exact path_plus p (path_back sym q) le_rfl
  have both : Mean u fun i => Mean u fun j => ¬ near i j ∧ ¬ near j i := by
    apply Eventually.mono first
    intro i h
    apply Eventually.and ((mean_neg _ _).mpr h)
    exact (mean_neg _ _).mpr fun e => none (b i)
      (Eventually.mono e fun j hj => within_longer hj (Nat.le_add_right _ _))
  obtain ⟨s,m,t,w,_⟩ := select_triples u top _ _ (fun _ _ _ => True) away both
    (by simp) (k+k)
  let l := fun i : Fin k => (⟨2*i.val,by omega⟩ : Fin (k+k))
  let q := fun i : Fin k => (⟨2*i.val+1,by omega⟩ : Fin (k+k))
  refine ⟨s ∘ l,s ∘ q,fun i j => ?_,?_,?_,?_⟩
  · simp only [comp_apply,m.le_iff_le,Fin.le_def,l,q]
    omega
  · rintro _ ⟨i,rfl⟩
    exact (t _).1
  · rintro _ ⟨i,rfl⟩
    exact (t _).2
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rcases lt_trichotomy (l i) (q j) with e|e|e
    · exact (w _ _ e).1
    · have := congrArg Fin.val e
      simp only [l,q] at this
      omega
    exact (w _ _ e).2

theorem ladder_ball (top : (u : Filter ℕ) ≤ atTop)
    (lad : ∀ i j, ProbeAt D p (a i) (b j) ↔ i ≤ j)
    (guard : ∀ v x y, D.binary v x y → x = y ∨ E x y)
    (sym : Simple E) (F : Finset X) :
    ∃ y, Mean u fun i => Within E (· ∉ F) (a i) (Sight p + Sight p) y := by
  by_contra! none
  obtain ⟨T,t,cut⟩ := distant_rows D F guard sym p
  let _ := Fintype.ofFinite T
  let k := Fintype.card T + 1
  obtain ⟨f,g,e,far⟩ := remote_ladder top sym F (escape_rows lad top F) none k
  let v : Fin k → Fin k → Fin 2 → X := fun i j => Fin.cons (a (f i)) (Fin.cons (b (g j)) Fin.elim0)
  have side : ∀ l, Side (Set.range (a ∘ f)) (Set.range (b ∘ g))
      (fun i j => v i j l) :=
    Fin.cases (Or.inl ⟨fun i => ⟨_,i,rfl⟩,fun _ _ => rfl⟩)
      (Fin.cases (Or.inr (Or.inl ⟨fun j => ⟨_,j,rfl⟩,fun _ _ => rfl⟩)) (fun i => i.elim0))
  obtain ⟨c,h⟩ := cut far v side
  have step (i j) (eq : c i = c j) : i ≤ j :=
    (e i j).mp ((lad _ _).mp ((h _ _ eq j).mpr ((lad _ _).mpr ((e j j).mpr le_rfl))))
  have inj : Injective c := fun i j eq => le_antisymm (step i j eq) (step j i eq.symm)
  have bound := Fintype.card_le_of_injective c inj
  rw [Fintype.card_fin] at bound
  exact Nat.not_succ_le_self _ bound

end SparseFO
