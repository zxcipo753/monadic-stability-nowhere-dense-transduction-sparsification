module
public import SparseFO.MatrixTuples

@[expose] public section
open Function Finset Filter
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {K : Structures L} {S : Type} {W : S → Type}
  {X Y A I J P : Type} {D : StructureOn L Y} {E : StructureOn T X}

def TupleOmission (D : StructureOn L Y) :=
  ∀ (I J P : Type) [Finite I] [Finite J] [Finite P] (f : RealFO L P (I ⊕ J)),
    ∃ d, ∀ M, ¬ Shreds (fun (a : I → Y) (b : J → Y) => RealSat D f M (Sum.elim a b)) d

def OldOmission (E : StructureOn T X) :=
  ∀ (I J : Type) [Finite I] [Finite J] (R : (I → X) → (J → X) → Prop),
    BinaryOver E Set.univ R → ∃ d, ¬ Shreds R d

theorem omit_limit [∀ i, Nonempty (W i)] (u : Ultrafilter S)
    (F : ∀ i, StructureOn L (W i)) (low : MatrixLow K 1 1)
    (mem : ∀ i, K _ (F i)) : TupleOmission (LimitModel F u) := by
  intro I J P _ _ _ f
  obtain ⟨d,h⟩ := matrix_finite low f
  refine ⟨d,?_⟩
  rintro m ⟨a,b,t⟩
  obtain ⟨n,marks⟩ := limit_marks u m
  have g (i j) : ∀ᶠ s in (u : Filter S),
      RealSat (F s) f (n s) (Sum.elim (LiftFactors (a i) s) (LiftFactors (b j) s)) ↔ i j := by
    let v := fun s => Sum.elim (LiftFactors (a i) s) (LiftFactors (b j) s)
    have eq : EmbedTuple u v = Sum.elim (a i) (b j) := by
      funext w
      rcases w with w|w
      · exact congrFun (factors_embed u (a i)) w
      exact congrFun (factors_embed u (b j)) w
    have ev := limit_truth (D := F) u f m n marks v
    rw [eq] at ev
    by_cases p : i j
    · exact Eventually.mono (ev.mp ((t i j).mpr p)) fun _ r => iff_of_true r p
    exact Eventually.mono ((mean_neg u _).mpr (fun r => p ((t i j).mp (ev.mpr r))))
      fun _ r => iff_of_false r p
  obtain ⟨s,hg⟩ := (eventually_all.mpr fun i => eventually_all.mpr (g i)).exists
  exact h _ _ (mem s) (n s) ⟨fun i => LiftFactors (a i) s,fun j => LiftFactors (b j) s,hg⟩

theorem omitted_over [Finite I] [Finite J] (h : TupleOmission D)
    {R : (I → Y) → (J → Y) → Prop} (o : BinaryOver D Set.univ R) :
    ∃ d, ¬ Shreds R d := by
  obtain ⟨P,_,f,m,_,eq⟩ := o
  obtain ⟨d,t⟩ := h I J P f
  refine ⟨d,?_⟩
  rintro ⟨a,b,e⟩
  exact t m ⟨a,b,fun i j => (eq _).trans (e i j)⟩

variable {s : CodeTests L T A} {q : (A → Y) → X}

theorem decoded_over [Finite A] (h : RealizesCodes s D E q)
    {R : (I → X) → Prop} (o : Over E Set.univ R) :
    Over D Set.univ (fun v => R (Decoded q v)) := by
  apply codes_over h _ o
  intro x _
  obtain ⟨u,e⟩ := h.onto x
  exact ⟨u,fun _ => trivial,e⟩

theorem decode_tuple (h : RealizesCodes s D E q) : Surjective (Decoded (I := I) q) := by
  intro a
  choose t e using fun i => h.onto (a i)
  exact ⟨fun z => t z.1 z.2,funext e⟩

theorem omit_interpreted [Finite A] (h : RealizesCodes s D E q)
    (low : TupleOmission D) : OldOmission E := by
  intro I J _ _ R o
  let U := fun (u : I × A → Y) (v : J × A → Y) => R (Decoded q u) (Decoded q v)
  have test : BinaryOver D Set.univ U := by
    let f : (I ⊕ J) × A → (I × A) ⊕ (J × A) :=
      fun w => Sum.elim (fun i => .inl (i,w.2)) (fun j => .inr (j,w.2)) w.1
    exact over_pre (decoded_over h o) f
  obtain ⟨d,no⟩ := omitted_over low test
  refine ⟨d,?_⟩
  rintro ⟨a,b,t⟩
  choose u hu using fun i => decode_tuple h (a i)
  choose v hv using fun j => decode_tuple h (b j)
  apply no
  refine ⟨u,v,fun i j => ?_⟩
  unfold U
  rw [hu,hv]
  exact t i j

end SparseFO
