module
public import SparseFO.MatrixBounds

@[expose] public section
open Function Finset Filter
open scoped Classical
namespace SparseFO
variable {I J : Type} [LinearOrder I] [LinearOrder J]

abbrev BipTest := Σ n m : ℕ, ∀ D : Pattern, (Fin n → Fin D.l) → (Fin m → Fin D.r) → Prop

structure BipPlacement (I J : Type) where
  stage : Pattern
  row : I → Fin stage.l
  col : J → Fin stage.r

def BipHomogeneous (B D : Pattern) (p : BipCopy B D) (t : BipTest) :=
  ∀ (u u' : Fin t.1 → Fin B.l) (v v' : Fin t.2.1 → Fin B.r), StrictMono u →
    StrictMono u' → StrictMono v → StrictMono v' → IndexedBits B u v = IndexedBits B u' v' →
    (t.2.2 D (p.val.1 ∘ u) (p.val.2 ∘ v) ↔ t.2.2 D (p.val.1 ∘ u') (p.val.2 ∘ v'))

theorem thin_bip (B : Pattern) (tests : Finset BipTest) :
    ∃ D, ∃ p : BipCopy B D, ∀ t ∈ tests, BipHomogeneous B D p t := by
  induction tests using Finset.induction_on generalizing B with
  | empty => exact ⟨B,⟨(id,id),⟨strictMono_id,strictMono_id⟩,fun _ _ => rfl⟩,by simp⟩
  | @insert t s _ ih =>
    obtain ⟨E,g⟩ := thin_shape B t.1 t.2.1 Prop
    obtain ⟨D,q,hq⟩ := ih E
    obtain ⟨p,hp⟩ := g (fun u v => t.2.2 D (q.val.1 ∘ u) (q.val.2 ∘ v))
    refine ⟨D,Follow q p,?_⟩
    intro c hc u w v z a b d e eq
    rcases mem_insert.mp hc with rfl|k
    · exact iff_of_eq (hp u v w z a d b e eq)
    apply hq c k _ _ _ _ (p.property.1.1.comp a) (p.property.1.1.comp b)
      (p.property.1.2.comp d) (p.property.1.2.comp e)
    funext i j
    exact (p.property.2 _ _).trans ((congrFun (congrFun eq i) j).trans (p.property.2 _ _).symm)

def FitsBip (r : I → J → Prop) (F : Finset I) (G : Finset J)
    (s : Finset BipTest) (w : BipPlacement I J) :=
  (∀ i ∈ F, ∀ j ∈ G, w.stage.bit (w.row i) (w.col j) = true ↔ r i j) ∧
  ∀ t ∈ s, ∀ (u u' : Fin t.1 → I) (v v' : Fin t.2.1 → J),
    StrictMono u → StrictMono u' → StrictMono v → StrictMono v' →
    (∀ i, u i ∈ F) → (∀ i, u' i ∈ F) → (∀ j, v j ∈ G) → (∀ j, v' j ∈ G) →
    (∀ i j, r (u i) (v j) ↔ r (u' i) (v' j)) →
    (t.2.2 w.stage (w.row ∘ u) (w.col ∘ v) ↔ t.2.2 w.stage (w.row ∘ u') (w.col ∘ v'))

theorem place_bip (r : I → J → Prop) (F : Finset I) (G : Finset J)
    (hf : F.Nonempty) (hg : G.Nonempty) (s : Finset BipTest) :
    ∃ w, FitsBip r F G s w := by
  let f := (Fintype.orderIsoFinOfCardEq ↥F rfl).symm
  let g := (Fintype.orderIsoFinOfCardEq ↥G rfl).symm
  let B := FinitePattern (fun (i : ↥F) (j : ↥G) => r i j)
  obtain ⟨D,p,h⟩ := thin_bip B s
  let a := fun i => f (if e : i ∈ F then ⟨i,e⟩ else ⟨hf.choose,hf.choose_spec⟩)
  let b := fun j => g (if e : j ∈ G then ⟨j,e⟩ else ⟨hg.choose,hg.choose_spec⟩)
  have ma : StrictMonoOn a (F : Set I) := by
    intro i x j y ij
    simpa [a,show i ∈ F from x,show j ∈ F from y] using ij
  have mb : StrictMonoOn b (G : Set J) := by
    intro i x j y ij
    simpa [b,show i ∈ G from x,show j ∈ G from y] using ij
  have bits (i) (x : i ∈ F) (j) (y : j ∈ G) : B.bit (a i) (b j) = true ↔ r i j := by
    simp [B,a,b,f,g,x,y]
  refine ⟨⟨D,p.val.1 ∘ a,p.val.2 ∘ b⟩,fun i x j y => ?_,?_⟩
  · exact (congrArg (· = true) (p.property.2 (a i) (b j)) |> iff_of_eq).trans (bits i x j y)
  intro t ht u w v z mu mw mv mz a₁ a₂ b₁ b₂ e
  apply h t ht (a ∘ u) (a ∘ w) (b ∘ v) (b ∘ z)
    (fun i j lt => ma (a₁ i) (a₁ j) (mu lt)) (fun i j lt => ma (a₂ i) (a₂ j) (mw lt))
    (fun i j lt => mb (b₁ i) (b₁ j) (mv lt)) (fun i j lt => mb (b₂ i) (b₂ j) (mz lt))
  funext i j
  exact Bool.eq_iff_iff.mpr ((bits _ (a₁ i) _ (b₁ j)).trans
    ((e i j).trans (bits _ (a₂ i) _ (b₂ j)).symm))

structure BipLaw (r : I → J → Prop) (u : Ultrafilter (BipPlacement I J)) : Prop where
  bits : ∀ i j, Mean u (fun w => w.stage.bit (w.row i) (w.col j) = true) ↔ r i j
  same : ∀ {n m : ℕ} (a b : Fin n → I) (c d : Fin m → J),
    StrictMono a → StrictMono b → StrictMono c → StrictMono d →
    (∀ i j, r (a i) (c j) ↔ r (b i) (d j)) →
    ∀ H : ∀ D : Pattern, (Fin n → Fin D.l) → (Fin m → Fin D.r) → Prop,
    Mean u (fun w => H w.stage (w.row ∘ a) (w.col ∘ c)) ↔
    Mean u (fun w => H w.stage (w.row ∘ b) (w.col ∘ d))

theorem bip_limit [Nonempty I] [Nonempty J] (r : I → J → Prop) :
    ∃ u : Ultrafilter (BipPlacement I J), BipLaw r u := by
  let x : I := Classical.ofNonempty
  let y : J := Classical.ofNonempty
  let S := Finset I × Finset J × Finset BipTest
  choose w h using fun s : S => place_bip r (insert x s.1) (insert y s.2.1)
    (insert_nonempty _ _) (insert_nonempty _ _) s.2.2
  let v := Ultrafilter.of (atTop : Filter S)
  have high (F G t) : ∀ᶠ s in (v : Filter S), (F,G,t) ≤ s :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  refine ⟨v.map w,?_,?_⟩
  · intro i j
    rw [Mean,Ultrafilter.coe_map,eventually_map]
    exact (eventually_congr ((high {i} {j} ∅).mono fun s e =>
      (h s).1 i (mem_insert_of_mem (e.1 (mem_singleton_self i))) j
        (mem_insert_of_mem (e.2.1 (mem_singleton_self j))))).trans (mean_const _ _)
  intro n m a b c d ma mb mc md e H
  let t : BipTest := ⟨n,m,H⟩
  simp only [Mean,Ultrafilter.coe_map,eventually_map]
  apply eventually_congr
  exact (high (univ.image a ∪ univ.image b) (univ.image c ∪ univ.image d) {t}).mono fun s k =>
    (h s).2 t (k.2.2 (mem_singleton_self _)) a b c d ma mb mc md
      (fun i => mem_insert_of_mem (k.1 (mem_union_left _ (mem_image_of_mem a (mem_univ i)))))
      (fun i => mem_insert_of_mem (k.1 (mem_union_right _ (mem_image_of_mem b (mem_univ i)))))
      (fun i => mem_insert_of_mem (k.2.1 (mem_union_left _ (mem_image_of_mem c (mem_univ i)))))
      (fun i => mem_insert_of_mem (k.2.1 (mem_union_right _ (mem_image_of_mem d (mem_univ i))))) e

end SparseFO
