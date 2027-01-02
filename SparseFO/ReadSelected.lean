module
public import SparseFO.BaseOrderTest

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X Y P V : Type} {c n w l : ℕ} {F : X → X → Prop} {K : GraphOrderClass}
  {E O : Y → Y → Prop} {R : FiberReader P c}
  [Finite Y] (d : FiberData R F E O n) (s : X → Fin n)
  (h : ℕ) (b : Y → Fin (w+1)) (p : Bare (CoreLang P w) TwoRoles)

def SelectedOrder (x y : X) :=
  KeyBefore (CoreData E O h b d.marks) p (d.row x (s x)) (d.row y (s y))

theorem compare_chosen (x y : V) (v : V → X) :
    ChosenSat d s h b (CompareChosen R p (d.center (v x)).1 (d.center (v y)).1 x y)
      (Prod.snd ∘ d.center ∘ v) ↔ SelectedOrder d s h b p (v x) (v y) := by
  let a := d.row (v x) (s (v x))
  let z := d.row (v y) (s (v y))
  let f := fun u : Bool → Y => Sum.elim u (Prod.snd ∘ d.center ∘ v)
  unfold ChosenSat CompareChosen
  simp only [RealSat,not_forall,not_not]
  constructor
  · rintro ⟨⟨i,j⟩,u,g,t,r⟩
    have m := (selected_row (V := Bool ⊕ V) d s h b (v x) i (.inr x) (.inl false) (f u) rfl).mp g
    have e := (selected_row (V := Bool ⊕ V) d s h b (v y) j (.inr y) (.inl true) (f u) rfl).mp t
    unfold SelectedOrder
    rw [m,e]
    exact (key_formula (V := Bool ⊕ V) d s h b p i j (.inl false) (.inl true) (f u)).mp r
  intro t
  let u := fun k : Bool => if k then z.2 else a.2
  exact ⟨(a.1,z.1),u,(selected_row (V := Bool ⊕ V) d s h b (v x) a.1 (.inr x) (.inl false) (f u) rfl).mpr rfl,
    (selected_row (V := Bool ⊕ V) d s h b (v y) z.1 (.inr y) (.inl true) (f u) rfl).mpr rfl,
    (key_formula (V := Bool ⊕ V) d s h b p a.1 z.1 (.inl false) (.inl true) (f u)).mpr t⟩

theorem read_selected :
    ReadsCopy (ReadOrderedBase R p) (CoreData E O h b d.marks) (ChosenMarks d s) d.center
      (OrderedData F (SelectedOrder d s h b p)) := by
  refine ⟨d.inj,fun _ _ => Set.Finite.mem_toFinset _,?_⟩
  rintro _ ⟨(_|_),i,j⟩ v
  · exact (host_instance d s h b _ i j (Prod.snd ∘ d.center ∘ v)).trans (d.edges _ _)
  exact compare_chosen d s h b p i j v

theorem choose_base_line [Fintype X] {S : Finset (RowQuery (CoreLang P w))}
    (u : UniformTests K R h S l) (m : K Y E O) (g : ChainColors O h b)
    (line : RowLine (CoreData E O h b d.marks) p {x | CoreAt O h x} S)
    (big : FiberSize c l (Fintype.card X) ≤ n) :
    ∃ f : X → Fin n, StrictLine (SelectedOrder d f h b p) := by
  obtain ⟨Z,T,key,t,a,e⟩ := line
  let val := fun x i => ((d.row x i).1,key (d.row x i).2)
  obtain ⟨f,inj⟩ := choose_distinct_keys val (fun x s h =>
    avoid_keys d u m g key e x s (le_trans
      (Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))) big))
  let f' := fun x => val x (f x)
  let r := Prioritize (fun i j : Fin c => i < j) T
  have o : StrictLine r := prioritize_line strict_lt_line t
  have eq : SelectedOrder d f h b p = fun x y => r (f' x) (f' y) := by
    funext x y
    exact propext (or_congr Iff.rfl (and_congr Iff.rfl (a _ _)))
  exact ⟨f,by rw [eq]; exact ⟨fun _ => o.1 _,fun _ _ _ => o.2.1 _ _ _,
    fun _ _ ne => o.2.2 _ _ (inj.ne ne)⟩⟩

end
end SparseFO
