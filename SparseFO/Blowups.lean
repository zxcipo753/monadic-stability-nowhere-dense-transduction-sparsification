module
public import SparseFO.RowDistances

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO

variable {c p : ℕ} {X Y : TrialStage → Type}

theorem no_forest_ladders [NeZero c] [∀ s, Nonempty (X s)]
    (E : StepGraph Y) (simple : ∀ s, Simple (E s)) (large : ∀ s, NoReturn (E s) s.2)
    (π : ∀ s, X s → Y s) (M : ∀ s, Marks c p (X s)) (f : FO 2 c p 2)
    (a b : ∀ s : TrialStage, Fin s.2 → Fin c × X s)
    (lad : ∀ s i j, Test (BinaryGraph (Blown (E s) (π s))) (M s) f (a s i) (b s j) ↔ i ≤ j) :
    False := by
  obtain ⟨U,law⟩ := index_limit Unit Blocks
  let W := FamilyAt X
  let G := FamilyAt Y
  let _ : ∀ w, Nonempty (W w) := fun w => inferInstanceAs (Nonempty (X w.stage))
  let x (i : ℕ) (w : TrialPlace) : Fin c × W w := a w.stage (w.pos (Late i))
  let y (i : ℕ) (w : TrialPlace) : Fin c × W w := b w.stage (w.pos (Late i))
  let m (w : TrialPlace) : Marks c p (W w) := M w.stage
  let q (w : TrialPlace) : W w → G w := π w.stage
  let r : StageRows Y := fun s i => π s (a s i).2
  refine forest_contradiction E r law simple large (CopyMap U q)
    (M := CopyMarks U m) (f := f) (a := fun i => CopyPoint U (x i))
    (b := fun i => CopyPoint U (y i)) ?_ (fun i => map_point U q (fun w => (x i w).2))
  intro i j
  have t := copy_truth U (Y := G) (fun w => E w.stage) q m f
    (fun w => PairEnv (x i w) (y j w))
  have eq : CopyEnv U (fun w => PairEnv (x i w) (y j w)) =
      PairEnv (CopyPoint U (x i)) (CopyPoint U (y j)) := by
    funext k; fin_cases k <;> rfl
  rw [eq] at t
  exact t.trans ((mean_congr U (fun w => lad w.stage (w.pos (Late i)) (w.pos (Late j)))).trans
    (late_cmp law i j))

variable {B : ℕ → Type}

/-- All isomorphic copies, with d independent twins at each base vertex. -/
def TwinGraphs (E : ∀ d, B d → B d → Prop) : Family 2 := fun V R =>
  ∃ d, 3 ≤ d ∧ ∃ e : V ≃ Fin d × B d,
    R = BinaryGraph (Blown (E d) (fun x => (e x).2))

theorem large_stage [∀ d, Finite (B d)] {E : ∀ d, B d → B d → Prop}
    {dom : FO 2 c p 1} {f : FO 2 c p 2}
    (all : ∀ n, Produces (TwinGraphs E) dom f n) (r : ℕ) :
    ∃ (V : Type) (_ : Nonempty V) (d : ℕ) (_ : 3 ≤ d) (_ : r ≤ d)
      (π : V → B d) (M : Marks c p V) (a b : Fin r → Fin c × V),
      ∀ i j, Test (BinaryGraph (Blown (E d) π)) M f (a i) (b j) ↔ i ≤ j := by
  let _ : ∀ d, Fintype (B d) := fun d => Fintype.ofFinite _
  let size := fun d => Fintype.card (Fin c × (Fin d × B d))
  let n := (range r).sup size + r + 1
  obtain ⟨V,_,_,⟨d,g,e,rfl⟩,M,h,t⟩ := all n
  let a := fun i : Fin n => (h (.inl i)).val
  let b := fun i : Fin n => (h (.inr i)).val
  have lad (i j) : Test (BinaryGraph (Blown (E d) (fun x => (e x).2))) M f (a i) (b j) ↔ i ≤ j :=
    t (.inl i) (.inr j)
  have inj : Injective ((Equiv.prodCongr (Equiv.refl (Fin c)) e) ∘ a) :=
    (Equiv.prodCongr _ _).injective.comp (ladder_injective lad)
  have bound : n ≤ size d := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  have ge : r ≤ d := by
    by_contra! lt
    have t : size d ≤ (range r).sup size := le_sup (f := size) (mem_range.mpr lt)
    unfold n at bound
    omega
  have rn : r ≤ n := by unfold n; omega
  exact ⟨V,⟨(a ⟨0,by unfold n; omega⟩).2⟩,d,g,ge,_,M,a ∘ Fin.castLE rn,b ∘ Fin.castLE rn,
    fun i j => lad _ _⟩

/-- The degree and the bipartition are unnecessary for stability. -/
theorem twin_blowups_stable [∀ d, Finite (B d)] (E : ∀ d, B d → B d → Prop)
    (simple : ∀ d, 3 ≤ d → Simple (E d)) (girth : ∀ d, 3 ≤ d → NoReturn (E d) d) :
    MonadicallyStable (TwinGraphs E) := by
  intro c p pos dom f all
  let _ : NeZero c := ⟨pos.ne'⟩
  choose V non d hd high π M a b lad using large_stage all
  let X := fun s : TrialStage => V s.2
  let Y := fun s : TrialStage => B (d s.2)
  let _ : ∀ s, Nonempty (X s) := fun s => non _
  exact no_forest_ladders (X := X) (Y := Y) (fun s => E (d s.2))
    (fun s => simple _ (hd _))
    (fun s z x y h j w => girth _ (hd _) _ _ _ h j (within_longer w (high _)))
    (fun s => π s.2) (fun s => M s.2) f (fun s => a s.2) (fun s => b s.2) (fun s => lad s.2)

end SparseFO
