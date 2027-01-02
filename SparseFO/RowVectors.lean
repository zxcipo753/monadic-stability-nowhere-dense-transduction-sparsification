module
public import SparseFO.RowLanguage

@[expose] public section
open Filter Function Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X U V I : Type} {D : StructureOn L X}
    {M : Set X} {W : I → Type} {a : ℕ → X} {n : ℕ}

/-- A test has one row argument and a possibly empty tuple of parameters. -/
abbrev RowQuery (L : ℕ → Type) :=
  Σ k : ℕ, Numbered L (Fintype.card (Fin k ⊕ Unit))

def Coincide (D : StructureOn L X) (M : Set X) (q : RowQuery L) (x y : X) :=
  ∀ v : Fin q.1 → X, InBase M v →
    (Interp D (FinTest q.2) (Sum.elim v (Point x)) ↔
      Interp D (FinTest q.2) (Sum.elim v (Point y)))

theorem all_rows_equal (h : ∀ q i, Coincide D M q (a i) (a 0)) : SameRows D M a := by
  intro T ht i
  obtain ⟨J,_,z,F,hz,hf,eq⟩ := parameters ht
  let _ := Fintype.ofFinite J
  let d := Fintype.card J
  let e := Fintype.equivFin J
  let f : J ⊕ Unit → Fin d ⊕ Unit := Sum.map e id
  obtain ⟨P,_,p,hp⟩ := unmarked_test (over_pre hf f)
  obtain ⟨q,g⟩ := all_tests p
  let v := z ∘ e.symm
  have matchTest (x : X) :
      Interp D (FinTest q) (Sum.elim v (Point x)) ↔ T (Point x) := by
    rw [← g,hp,eq]
    have k : (Sum.elim v (Point x) ∘ f) ∘ Sum.inl = z := by
      funext j
      simp [v,f]
    rw [k]
    rfl
  exact (matchTest _).symm.trans ((h ⟨d,q⟩ i v (fun _ => hz _)).trans (matchTest _))

theorem coincidence_limit (s : RowLanguage L U V) [∀ i, Nonempty (W i)]
    (F : ∀ i, StructureOn L (W i)) (u : Ultrafilter I)
    (q : RowQuery L) (x y : ∀ i, W i)
    (h : Mean u fun i => Coincide (F i) (SectionSet s (F i)) q (x i) (y i)) :
    Coincide (LimitModel F u) (SectionSet s (LimitModel F u)) q
      (LiftPoint u x) (LiftPoint u y) := by
  intro v hv
  have inside : Mean u fun i => InBase (SectionSet s (F i)) (LiftFactors v i) := by
    apply eventually_all.mpr
    intro j
    apply (section_limit s F u (fun i => LiftFactors v i j)).mp
    change EmbedTuple u (LiftFactors v) j ∈ _
    rw [factors_embed]
    exact hv j
  have go (w : ∀ i, W i) :
      Interp (LimitModel F u) (FinTest q.2) (Sum.elim v (Point (LiftPoint u w))) ↔
        Mean u fun i => Interp (F i) (FinTest q.2) (Sum.elim (LiftFactors v i) (Point (w i))) := by
    have t := interp_two (D := F) u (FinTest q.2) (LiftFactors v) (fun i => Point (w i))
    rw [factors_embed] at t
    exact t
  rw [go,go]
  exact eventually_congr (Eventually.mono (Eventually.and h inside) fun i t => t.1 _ t.2)

def Matching (D : StructureOn L X) (M : Set X) (S : Finset (RowQuery L)) (x y : X) :=
  ∀ q ∈ S, Coincide D M q x y

def RowBound (D : StructureOn L X) (M : Set X) (S : Finset (RowQuery L))
    (R : X → X → Prop) (l : ℕ) :=
  ∀ a b : Fin l → X, (∀ i j, R (a i) (b j) ↔ i ≤ j) →
    ¬ ∀ i j, Matching D M S (a i) (a j)

theorem vector_multiplicity {S : Finset (RowQuery L)} {R : X → X → Prop} {l m : ℕ}
    (h : RowBound D M S R l) (f g : Fin n → X) (lad : ∀ i j, R (f i) (g j) ↔ i ≤ j)
    (c : Fin n → Fin m) (same : ∀ i j, c i = c j → Matching D M S (f i) (f j)) :
    n ≤ (l-1)*m := by
  by_contra! gt
  obtain ⟨k,hk⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c
    (by simpa [Nat.mul_comm] using gt :
      Fintype.card (Fin m) * (l-1) < Fintype.card (Fin n))
  let t := univ.filter (fun i => c i = k)
  have enough : l ≤ t.card := by
    change l-1 < t.card at hk
    omega
  let e := (Fin.castLEOrderEmb enough).trans (t.orderEmbOfFin rfl)
  have ck (i) : c (e i) = k :=
    (mem_filter.mp (t.orderEmbOfFin_mem rfl (Fin.castLE enough i))).2
  exact h (f ∘ e) (g ∘ e) (fun i j => (lad _ _).trans e.map_rel_iff)
    (fun i j => same _ _ ((ck i).trans (ck j).symm))

end SparseFO
