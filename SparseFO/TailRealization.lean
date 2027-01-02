module
public import SparseFO.BipartiteShift
public import SparseFO.RealSplitting

@[expose] public section
open Function Filter
open scoped Classical
namespace SparseFO
variable {L : ℕ → Type} {I J X H G : Type} [LinearOrder H] [LinearOrder G]
    {D : StructureOn L X} {M B : Set X} {r : LeftAxis H → G → Prop}
    {x : LeftAxis H → X} {y : G → X}

/-- A block with the given finite pattern is repeated at the one entries.
The other blocks are filled with zeroes. -/
def RichIndices (r : LeftAxis H → G → Prop) :=
  ∀ (m k d : ℕ) (P : Fin m → Fin k → Prop),
    ∃ (a : (Fin d → Prop) → Fin m → H) (b : Fin d → Fin k → G),
      (∀ i, StrictMono (a i)) ∧ (∀ j, StrictMono (b j)) ∧
      ∀ i j u v, r (TailIndex (a i u)) (b j v) ↔ i j ∧ P u v

theorem tail_mono {m : ℕ} {a : Fin m → H} (h : StrictMono a) :
    StrictMono (TailIndex ∘ a) := fun _ _ e => Sum.Lex.inr_lt_inr_iff.mpr (h e)

theorem tail_replace (rich : RichIndices r) (zero : ∀ i j, ¬ r (Initial i) j)
    (inv : TailInvariant D M r x y) (low : OldOmission D)
    {m k : ℕ} {R : (Fin m → X) → (Fin k → X) → Prop}
    (o : BinaryOver D M R) {a : Fin m → H} {b : Fin k → G}
    (ha : StrictMono a) (hb : StrictMono b) (hit : R (x ∘ TailIndex ∘ a) (y ∘ b)) :
    ∃ c : Fin m → ℕ, R (x ∘ Initial ∘ c) (y ∘ b) := by
  obtain ⟨n,t⟩ := inv m k R o
  let c := fun i : Fin m => n+i.val
  have mc : StrictMono (Initial (H := H) ∘ c) := fun _ _ e =>
    Sum.Lex.inl_lt_inl_iff.mpr (Nat.add_lt_add_left e n)
  have early : AfterPrefix n (Initial (H := H) ∘ c) := fun i j =>
    Sum.Lex.inl_lt_inl_iff.mpr (i.isLt.trans_le (Nat.le_add_right _ _))
  have late (v : Fin m → H) : AfterPrefix n (TailIndex ∘ v) :=
    fun _ _ => Sum.Lex.inl_lt_inr _ _
  refine ⟨c,?_⟩
  by_contra fail
  obtain ⟨d,no⟩ := low _ _ _ (over_top o)
  obtain ⟨u,v,mu,mv,e⟩ := rich m k d (fun i j => r (TailIndex (a i)) (b j))
  apply no
  refine ⟨fun i => x ∘ TailIndex ∘ u i,fun j => y ∘ v j,fun i j => ?_⟩
  by_cases g : i j
  · have s := t _ _ _ _ (tail_mono (mu i)) (tail_mono ha) (mv j) hb
      (late _) (late _) (fun z w => (e i j z w).trans (and_iff_right g))
    exact iff_of_true (s.mpr hit) g
  have s := t _ _ _ _ (tail_mono (mu i)) mc (mv j) hb (late _) early
    (fun z w => iff_of_false (fun p => g ((e i j z w).mp p).1) (zero _ _))
  exact iff_of_false (fun p => fail (s.mp p)) g

theorem sort_range {V : Type} [LinearOrder V] [Finite I] (f : I → V) :
    ∃ n, ∃ a : Fin n → V, StrictMono a ∧ ∃ p : I → Fin n, a ∘ p = f := by
  let _ := Fintype.ofFinite I
  let s := Finset.univ.image f
  let e := s.orderIsoOfFin rfl
  refine ⟨s.card,fun i => (e i).val,fun _ _ h => e.strictMono h,
    fun i => e.symm ⟨f i,Finset.mem_image_of_mem f (Finset.mem_univ i)⟩,?_⟩
  funext i
  simp

theorem tail_fs (rich : RichIndices r) (zero : ∀ i j, ¬ r (Initial i) j)
    (inv : TailInvariant D M r x y) (low : OldOmission D)
    (sub : B ⊆ M) (early : ∀ i, x (Initial i) ∈ B) :
    SetFS D B (Set.range (x ∘ TailIndex)) (Set.range y) := by
  intro I J _ _ a b ha hb R o hit
  choose u hu using (show ∀ i, ∃ h, x (TailIndex h) = a i from ha)
  choose v hv using (show ∀ j, ∃ g, y g = b j from hb)
  obtain ⟨m,l,ml,p,rfl⟩ := sort_range u
  obtain ⟨k,t,mt,q,rfl⟩ := sort_range v
  let F := fun (s : Fin m → X) (z : Fin k → X) => R (s ∘ p) (z ∘ q)
  have e : BinaryOver D M F := over_pre (larger_base o sub) (Sum.map p q)
  have aa : x ∘ TailIndex ∘ l ∘ p = a := funext hu
  have bb : y ∘ t ∘ q = b := funext hv
  rw [← aa,← bb] at hit
  obtain ⟨c,h⟩ := tail_replace rich zero inv low e ml mt hit
  rw [← bb]
  exact ⟨x ∘ Initial ∘ c ∘ p,fun i => early _,h⟩

end SparseFO
