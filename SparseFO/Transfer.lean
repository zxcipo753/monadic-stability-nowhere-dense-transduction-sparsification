module
public import SparseFO.Power
public import SparseFO.Passage

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {T I J P : Type} {W : T → Type} {D : ∀ t, StructureOn L (W t)}

def EmbedTuple (U : Ultrafilter T) (a : ∀ t, I → W t) : I → Ultra U W :=
  fun i => LiftPoint U fun t => a t i

noncomputable def LiftFactors {U : Ultrafilter T} (a : I → Ultra U W) (t : T) (i : I) :=
  (a i).out t

theorem factors_embed (U : Ultrafilter T) (a : I → Ultra U W) :
    EmbedTuple U (LiftFactors a) = a := funext fun i => Quotient.out_eq (a i)

theorem embed_factors [Finite I] (U : Ultrafilter T) (a : ∀ t, I → W t) :
    Mean U fun t => LiftFactors (EmbedTuple U a) t = a t := by
  have e : ∀ᶠ t in (U : Filter T), ∀ i, LiftFactors (EmbedTuple U a) t i = a t i :=
    eventually_all.mpr fun i => (lift_equal U _ _).mp (Quotient.out_eq (EmbedTuple U a i))
  exact e.mono fun _ => funext

noncomputable def LimitModel (D : ∀ t, StructureOn L (W t)) (U : Ultrafilter T) :
    StructureOn L (Ultra U W) :=
  fun k r a => Mean U fun t => D t k r (LiftFactors a t)

/-- Transfer with arbitrary internal interpretations of all marks.
The application to finite marks uses a fixed finite index set for each mark. -/
theorem limit_truth [∀ t, Nonempty (W t)] (U : Ultrafilter T) (f : RealFO L P I)
    (m : P → Finset (Ultra U W)) (n : ∀ t, P → Finset (W t))
    (marks : ∀ p x, LiftPoint U x ∈ m p ↔ Mean U (fun t => x t ∈ n t p))
    (a : ∀ t, I → W t) :
    RealSat (LimitModel D U) f m (EmbedTuple U a) ↔ Mean U (fun t => RealSat (D t) f (n t) (a t)) := by
  induction f with
  | eq i j => exact lift_equal U _ _
  | atom r v =>
    simp only [RealSat,LimitModel]
    exact eventually_congr (Eventually.mono (embed_factors U (fun t => a t ∘ v))
      fun t e => iff_of_eq (congrArg (D t _ r) e))
  | mark p v => exact marks _ _
  | neg f ih => simp only [RealSat,ih m n marks,mean_neg]
  | conj f g ih jh =>
    simp only [RealSat,ih m n marks,jh m n marks,Mean,eventually_and]
  | allOf f ih =>
    simp only [RealSat,fun i => ih i m n marks,Mean,eventually_all]
  | @ex P I J _ f ih =>
    have aux (b : ∀ t, J → W t) :
        Sum.elim (EmbedTuple U b) (EmbedTuple U a) = EmbedTuple U (fun t => Sum.elim (b t) (a t)) :=
      by funext i; cases i <;> rfl
    simp only [RealSat]
    constructor
    · rintro ⟨b,h⟩
      rw [← factors_embed U b,aux] at h
      exact Eventually.mono ((ih m n marks _).mp h) fun _ e => ⟨_,e⟩
    intro h
    have ex (t : T) : ∃ b, (∃ y, RealSat (D t) f (n t) (Sum.elim y (a t))) →
        RealSat (D t) f (n t) (Sum.elim b (a t)) := by
      by_cases g : ∃ y, RealSat (D t) f (n t) (Sum.elim y (a t))
      · exact ⟨g.choose,fun _ => g.choose_spec⟩
      exact ⟨fun _ => Classical.ofNonempty,fun e => (g e).elim⟩
    choose b hb using ex
    refine ⟨EmbedTuple U b,?_⟩
    rw [aux,ih m n marks]
    exact Eventually.mono h hb
  | subst g h f ih => exact ih (m ∘ g) (fun t => n t ∘ g) (fun p => marks (g p)) _

theorem limit_marks (U : Ultrafilter T) (m : P → Finset (Ultra U W)) :
    ∃ n : ∀ t, P → Finset (W t), ∀ p x, LiftPoint U x ∈ m p ↔ Mean U (fun t => x t ∈ n t p) := by
  refine ⟨fun t p => (m p).image (fun z => z.out t),fun p x => ?_⟩
  rw [← show Mean U (fun t => ∃ i : ↥(m p), i.val.out t = x t) ↔
      Mean U (fun t => x t ∈ (m p).image (fun z => z.out t)) from
    mean_congr U (fun t => by simp)]
  rw [← finite_mean_exists U (fun i : ↥(m p) => fun t => i.val.out t = x t)]
  simp only [← lift_equal,show ∀ z : Ultra U W, LiftPoint U z.out = z from Quotient.out_eq]
  simp


abbrev LadderBook (L : ℕ → Type) := ∀ P : Type, [Finite P] → BlockFO L P 1 1 → ℕ

def Gamma (h : LadderBook L) : Structures L := fun X F =>
  Nonempty X ∧ ∀ P : Type, [Finite P] → ∀ (f : BlockFO L P 1 1) m,
    ¬ Ladder (Evaluate F f m) (h P f + 1)

theorem gamma_bounds (h : LadderBook L) : SingletonBounds (Gamma h) :=
  fun P _ f => ⟨_,fun _ _ mem => mem.2 P f⟩

theorem gamma_limit {h : LadderBook L} (U : Ultrafilter T)
    (mem : ∀ t, Gamma h (W t) (D t)) : Gamma h _ (LimitModel D U) := by
  let _ : ∀ t, Nonempty (W t) := fun t => (mem t).1
  refine ⟨⟨LiftPoint U (fun _ => Classical.ofNonempty)⟩,?_⟩
  rintro P _ f m ⟨a,b,lad⟩
  obtain ⟨r,hr⟩ := limit_marks U m
  have hit (i j) : ∀ᶠ t in (U : Filter T),
      Evaluate (D t) f (r t) (LiftFactors (a i) t) (LiftFactors (b j) t) ↔ i ≤ j := by
    let v := fun t => Sum.elim (LiftFactors (a i) t) (LiftFactors (b j) t)
    have ev := limit_truth (D := D) U f m r hr v
    have same : EmbedTuple U v = Sum.elim (a i) (b j) := by
      funext x
      cases x with
      | inl k => exact congrFun (factors_embed U (a i)) k
      | inr k => exact congrFun (factors_embed U (b j)) k
    rw [same] at ev
    by_cases g : i ≤ j
    · exact Eventually.mono (ev.mp ((lad i j).mpr g)) fun _ e => iff_of_true e g
    exact Eventually.mono ((mean_neg U _).mpr (fun h => g ((lad i j).mp (ev.mpr h))))
      fun _ e => iff_of_false e g
  obtain ⟨t,ok⟩ := (eventually_all.mpr fun i => eventually_all.mpr (hit i)).exists
  exact (mem t).2 P f (r t) ⟨_,_,ok⟩

abbrev Bare (L : ℕ → Type) (I : Type) := RealFO L Empty I
def Interp {X : Type} (F : StructureOn L X) (p : Bare L I) (a : I → X) :=
  RealSat F p Empty.elim a

theorem interp_limit [∀ t, Nonempty (W t)] (U : Ultrafilter T) (p : Bare L I)
    (a : ∀ t, I → W t) :
    Interp (LimitModel D U) p (EmbedTuple U a) ↔ Mean U (fun t => Interp (D t) p (a t)) :=
  limit_truth U p _ _ (fun i => i.elim) a

theorem interp_two [∀ t, Nonempty (W t)] (U : Ultrafilter T) (p : Bare L (I ⊕ J))
    (a : ∀ t, I → W t) (b : ∀ t, J → W t) :
    Interp (LimitModel D U) p (Sum.elim (EmbedTuple U a) (EmbedTuple U b)) ↔
    Mean U (fun t => Interp (D t) p (Sum.elim (a t) (b t))) := by
  have aux : Sum.elim (EmbedTuple U a) (EmbedTuple U b) =
      EmbedTuple U (fun t => Sum.elim (a t) (b t)) := by funext i; cases i <;> rfl
  rw [aux]
  exact interp_limit _ _ _

end SparseFO
