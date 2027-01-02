module
public import SparseFO.SparsePanels

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} {A : Bare L Unit → Prop} {X I J : Type}
  {D : StructureOn L X} {R T : Signal L I}

theorem read_congr (h : Readable K A R)
    (e : ∀ X D, K X D → ∀ v, R X D v ↔ T X D v) : Readable K A T := by
  filter_upwards [h] with s hs
  intro n f
  obtain ⟨p,t⟩ := hs n f
  exact ⟨p,fun _ _ m _ => (t _ _ m _).trans (e _ _ m _)⟩

theorem read_eq (i j : I) : Readable K A (fun _ _ v => v i = v j) :=
  Eventually.of_forall fun _ _ f => ⟨.eq (f i) (f j),fun _ _ _ _ => Iff.rfl⟩

theorem read_one (p : Bare L Unit) (i : I) :
    Readable K A (fun _ D v => InsideTag D p (v i)) := by
  filter_upwards [eventually_ge_atTop ((∅,{p},∅) : Panel K A)] with s hs
  obtain ⟨j,hj⟩ := label_at (s := s.2.1) (hs.2.1 (mem_singleton_self p))
  exact fun _ f => ⟨.unary j (f i), fun X D _ a => by rw [panel_unary,hj]; rfl⟩

theorem read_link {p : Bare L TwoRoles} (h : SmallLink K p) (i j : I) :
    Readable K A (fun _ D v => Interp D p (AtTwo (v i) (v j))) := by
  let u : Subtype (SmallLink K) := ⟨p,h⟩
  filter_upwards [eventually_ge_atTop ((∅,∅,{u}) : Panel K A)] with s hs
  obtain ⟨k,hk⟩ := label_at (s := s.2.2) (hs.2.2 (mem_singleton_self u))
  exact fun _ f => ⟨.binary k (f i) (f j),fun X D _ a => by rw [panel_binary,hk]; rfl⟩

theorem read_pre (h : Readable K A R) (f : I → J) :
    Readable K A (fun X D v => R X D (v ∘ f)) :=
  h.mono fun _ e n g => e n (g ∘ f)

theorem read_not (h : Readable K A R) : Readable K A (fun X D v => ¬ R X D v) := by
  filter_upwards [h] with s hs
  intro n f
  obtain ⟨p,t⟩ := hs n f
  exact ⟨.neg p,fun _ _ m _ => not_congr (t _ _ m _)⟩

theorem read_and (h : Readable K A R) (e : Readable K A T) :
    Readable K A (fun X D v => R X D v ∧ T X D v) := by
  filter_upwards [h,e] with s hs es
  intro n f
  obtain ⟨p,t⟩ := hs n f
  obtain ⟨q,u⟩ := es n f
  exact ⟨.conj p q,fun _ _ m _ => and_congr (t _ _ m _) (u _ _ m _)⟩

theorem read_or (h : Readable K A R) (e : Readable K A T) :
    Readable K A (fun X D v => R X D v ∨ T X D v) :=
  read_congr (read_not (read_and (read_not h) (read_not e))) (by intros; tauto)

theorem panel_conjoin (s : Panel K A) {n : ℕ} (p : J → PanelText s n)
    (l : List J) (D : StructureOn L X) (a : Fin n → X) :
    AtPanel s D (Conjoin p l) a ↔ ∀ j ∈ l, AtPanel s D (p j) a := by
  induction l with
  | nil =>
    rw [Conjoin]
    change (¬ AtPanel s D (.ex (.neg (.eq 0 0))) a) ↔ _
    rw [panel_ex]
    exact iff_of_true (fun ⟨_,_,h⟩ => h rfl) (by simp)
  | cons j l ih =>
    simp only [Conjoin,List.forall_mem_cons]
    exact and_congr Iff.rfl ih

theorem read_all [Finite J] {F : J → Signal L I} (h : ∀ j, Readable K A (F j)) :
    Readable K A (fun X D v => ∀ j, F j X D v) := by
  let _ := Fintype.ofFinite J
  filter_upwards [eventually_all.mpr h] with s hs
  intro n f
  choose p t using fun j => hs j n f
  exact ⟨Conjoin p univ.toList,fun _ _ m a => by simp [panel_conjoin,t _ _ _ m]⟩

theorem read_any [Finite J] {F : J → Signal L I} (h : ∀ j, Readable K A (F j)) :
    Readable K A (fun X D v => ∃ j, F j X D v) :=
  read_congr (read_not (read_all fun j => read_not (h j))) (by intros; simp)

theorem panel_quantify (s : Panel K A) (m : ℕ) {n : ℕ}
    (F : ∀ X, StructureOn L X → (Fin m → X) → (Fin n → X) → Prop)
    (h : ∀ (k : ℕ) (j : Fin m → Fin k) (t : Fin n → Fin k), ∃ p : PanelText s k,
      ∀ X D, K X D → ∀ v, AtPanel s D p v ↔ F X D (v ∘ j) (v ∘ t)) :
    ∃ p : PanelText s n, ∀ X D, K X D → ∀ v, AtPanel s D p v ↔
      ∃ u, (∀ j, InsideTag D (PanelView s).dom (u j)) ∧ F X D u v := by
  induction m generalizing n with
  | zero =>
    obtain ⟨p,g⟩ := h n Fin.elim0 id
    refine ⟨p,fun X D a v => (g X D a v).trans ?_⟩
    exact ⟨fun e => ⟨_,fun i => i.elim0,e⟩,fun ⟨u,_,e⟩ =>
      by rw [Subsingleton.elim (v ∘ Fin.elim0) u]; exact e⟩
  | succ m ih =>
    let H := fun X D u (v : Fin (n+1) → X) => F X D (Fin.cons (v 0) u) (v ∘ Fin.succ)
    have step (k : ℕ) (j : Fin m → Fin k) (t : Fin (n+1) → Fin k) :
        ∃ p : PanelText s k, ∀ X D, K X D → ∀ v, AtPanel s D p v ↔ H X D (v ∘ j) (v ∘ t) := by
      obtain ⟨p,g⟩ := h k (Fin.cons (t 0) j) (t ∘ Fin.succ)
      refine ⟨p,fun X D a v => (g X D a v).trans ?_⟩
      rw [show v ∘ Fin.cons (t 0) j = Fin.cons (v (t 0)) (v ∘ j) by
        funext i; cases i using Fin.cases <;> simp]
      exact Iff.rfl
    obtain ⟨p,g⟩ := ih H step
    refine ⟨.ex p,fun X D a v => ?_⟩
    have tail (x : X) : (Fin.cons x v : Fin (n+1) → X) ∘ Fin.succ = v :=
      funext fun j => Fin.cons_succ _ _ _
    simp only [panel_ex,g _ _ a,H,Fin.cons_zero,tail]
    constructor
    · rintro ⟨x,hx,u,hu,e⟩
      exact ⟨Fin.cons x u,Fin.cases hx (fun j => hu j),e⟩
    rintro ⟨u,hu,e⟩
    exact ⟨u 0,hu _,u ∘ Fin.succ,fun _ => hu _,by
      rw [show (Fin.cons (u 0) (u ∘ Fin.succ) : Fin (m+1) → X) = u by
        funext i; cases i using Fin.cases <;> simp]; exact e⟩

theorem read_block [Finite J] {F : Signal L (J ⊕ I)} (h : Readable K A F)
    (cov : ∀ᶠ s : Panel K A in atTop, ∀ X D, K X D → ∀ u v, F X D (Sum.elim u v) →
      ∀ j, InsideTag D (PanelView s).dom (u j)) :
    Readable K A (fun X D v => ∃ u, F X D (Sum.elim u v)) := by
  let _ := Fintype.ofFinite J
  let e := Fintype.equivFin J
  filter_upwards [h,cov] with s hs cs
  intro n f
  let H := fun X D u (v : Fin n → X) => F X D (Sum.elim (u ∘ e) (v ∘ f))
  have step (k : ℕ) (j : Fin (Fintype.card J) → Fin k) (t : Fin n → Fin k) :
      ∃ p : PanelText s k, ∀ X D, K X D → ∀ v, AtPanel s D p v ↔ H X D (v ∘ j) (v ∘ t) := by
    obtain ⟨p,g⟩ := hs k (Sum.elim (j ∘ e) (t ∘ f))
    refine ⟨p,fun X D a v => (g X D a v).trans ?_⟩
    rw [show v ∘ Sum.elim (j ∘ e) (t ∘ f) = Sum.elim ((v ∘ j) ∘ e) ((v ∘ t) ∘ f) by
      funext z; cases z <;> rfl]
  obtain ⟨p,g⟩ := panel_quantify s _ H step
  refine ⟨p,fun X D a v => (g X D a v).trans ?_⟩
  exact ⟨fun ⟨u,_,t⟩ => ⟨_,t⟩,fun ⟨u,t⟩ =>
    ⟨u ∘ e.symm,fun _ => cs _ _ a _ _ t _,by simpa [H,comp_assoc] using t⟩⟩

end
end SparseFO
