module
public import SparseFO.FiberLadders

@[expose] public section
open Filter Function Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X Y I J V P : Type}
  {D : StructureOn L X} {M A : Set X} {E : StructureOn L Y} {f : X → Y}

noncomputable def PutMarks (m : P → Finset J) (u : J → X) (p : P) := (m p).image u

theorem parameter_test (D : StructureOn L X) (p : RealFO L P V) (m : P → Finset J) :
    Over D ∅ (fun a : J ⊕ V → X => RealSat D p (PutMarks m (a ∘ Sum.inl)) (a ∘ Sum.inr)) := by
  induction p with
  | eq i j => exact plain_eq D (Sum.inr i) (Sum.inr j)
  | atom r v => exact ⟨Empty,inferInstance,.atom r (Sum.inr ∘ v),Empty.elim,
      fun i => i.elim,fun _ => Iff.rfl⟩
  | mark i j =>
    apply over_congr (over_not (over_all fun k : ↥(m i) =>
      over_not (plain_eq D (Sum.inl k.val) (Sum.inr j))))
    intro a
    simp [RealSat,PutMarks]
  | neg _ ih => exact over_not (ih m)
  | conj _ _ ih jh => exact over_and (ih m) (jh m)
  | allOf _ ih => exact over_all (fun i => ih i m)
  | subst g h _ ih => exact over_pre (ih (m ∘ g)) (Sum.map id h)
  | @ex _ V B _ p ih =>
    let g : J ⊕ (B ⊕ V) → B ⊕ (J ⊕ V) :=
      Sum.elim (fun j => .inr (.inl j)) (Sum.map id Sum.inr)
    apply over_congr (over_ex (over_pre (ih m) g))
    intro a
    rw [RealSat]
    apply exists_congr
    intro b
    have eq : (Sum.elim b a ∘ g) ∘ Sum.inr = Sum.elim b (a ∘ Sum.inr) :=
      by funext z; cases z <;> rfl
    rw [eq]
    exact Iff.rfl

theorem parameters {R : (I → X) → Prop} (h : Over D M R) :
    ∃ (J : Type) (_ : Finite J) (u : J → X) (F : (J → X) → (I → X) → Prop),
      InBase M u ∧ BinaryOver D ∅ F ∧ ∀ v, R v ↔ F u v := by
  obtain ⟨P,_,p,m,hm,t⟩ := h
  let J := Σ i, ↥(m i)
  let u := fun j : J => j.2.val
  let b := fun i => univ.image (fun k : ↥(m i) => (⟨i,k⟩ : J))
  have eq : PutMarks b u = m := by
    funext i
    ext x
    simp [PutMarks,b,u]
  refine ⟨J,inferInstance,u,(fun a v => RealSat D p (PutMarks b a) v),
    fun j => hm _ j.2.property,parameter_test D p b,fun v => ?_⟩
  dsimp only
  rw [eq]
  exact (t _).symm

theorem unmarked_test {R : (I → X) → Prop} (h : Over D ∅ R) :
    ∃ (P : Type) (_ : Finite P) (p : RealFO L P I),
      ∀ a, RealSat D p (fun _ => ∅) a ↔ R a := by
  obtain ⟨P,_,p,m,hm,t⟩ := h
  have eq : m = fun _ => ∅ := funext fun i =>
    eq_empty_iff_forall_notMem.mpr (fun _ u => hm i u)
  exact ⟨P,inferInstance,p,eq ▸ t⟩

theorem pull_diagram [Finite I] (h : KeepsDiagram D E A f)
    {R : (I → Y) → Prop} (hr : Over E ∅ R) :
    ∃ S, Over D ∅ S ∧ ∀ v, InBase A v → (R (f ∘ v) ↔ S v) := by
  obtain ⟨P,_,p,e⟩ := unmarked_test hr
  exact ⟨RealSat D p (fun _ => ∅),⟨P,inferInstance,p,_,by simp,fun _ => Iff.rfl⟩,
    fun v hv => (e _).symm.trans (h I P p v hv).symm⟩

theorem diagram_base (h : KeepsDiagram D E A f) (el : ElementaryBase D M) (sub : M ⊆ A) :
    ElementaryBase E (f '' M) := by
  rintro I _ R hr ⟨v,t⟩
  obtain ⟨J,_,u,F,hu,hf,g⟩ := parameters hr
  choose w hw ew using hu
  have e : f ∘ w = u := funext ew
  subst u
  have aw : InBase A w := fun i => sub (hw i)
  obtain ⟨P,_,p,ep⟩ := unmarked_test hf
  have ev := h J P (.ex (.subst id Sum.swap p)) w aw
  have ok : RealSat E (.ex (.subst id Sum.swap p)) (fun _ => ∅) (f ∘ w) := by
    refine ⟨v,?_⟩
    have eq : Sum.elim v (f ∘ w) ∘ Sum.swap = Sum.elim (f ∘ w) v :=
      by funext z; cases z <;> rfl
    simp only [RealSat,comp_id,eq]
    exact (ep _).mpr ((g _).mp t)
  obtain ⟨b,hb⟩ := ev.mpr ok
  let T := fun a => RealSat D p (fun _ => ∅) a
  have plain : Over D ∅ T := ⟨P,inferInstance,p,_,by simp,fun _ => Iff.rfl⟩
  have eq : Sum.elim b w ∘ Sum.swap = Sum.elim w b := by funext z; cases z <;> rfl
  have ex' : ∃ b, T (Sum.elim w b) := ⟨b,by rw [← eq]; exact hb⟩
  obtain ⟨b,bm,bt⟩ := el I _ (over_fix (larger_base plain (Set.empty_subset M)) id hw) ex'
  have all : InBase A (Sum.elim w b) := by rintro (j|i); exact aw j; exact sub (bm i)
  exact ⟨f ∘ b,fun i => ⟨_,bm i,rfl⟩,(g _).mpr ((ep _).mp ((h _ _ p _ all).mp bt))⟩

end SparseFO
