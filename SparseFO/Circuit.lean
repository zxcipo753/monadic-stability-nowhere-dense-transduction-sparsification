module
public import SparseFO.Sampling
public import Mathlib.Logic.Equiv.List
public import Mathlib.Data.List.Sublists

@[expose] public section
open Filter
namespace SparseFO

inductive Circuit (A : Type) where
  | truth
  | atom : A → Circuit A
  | neg : Circuit A → Circuit A
  | both : Circuit A → Circuit A → Circuit A

variable {A : Type}

def RunBits (e : A → Bool) : Circuit A → Bool
  | .truth => true
  | .atom a => e a
  | .neg p => !(RunBits e p)
  | .both p q => RunBits e p && RunBits e q

def Wires : Circuit A → List A
  | .truth => []
  | .atom a => [a]
  | .neg p => Wires p
  | .both p q => Wires p ++ Wires q

def ImpliesBits (p q : Circuit A) := Circuit.neg (.both p (.neg q))
def SameBits (p q : Circuit A) := Circuit.both (ImpliesBits p q) (ImpliesBits q p)

theorem run_imp (e : A → Bool) (p q : Circuit A) :
    RunBits e (ImpliesBits p q) = true ↔ (RunBits e p = true → RunBits e q = true) := by
  cases h : RunBits e p <;> simp [RunBits,ImpliesBits,h]

theorem run_same (e : A → Bool) (p q : Circuit A) :
    RunBits e (SameBits p q) = true ↔ (RunBits e p = true ↔ RunBits e q = true) := by
  simp only [SameBits, RunBits, Bool.and_eq_true, run_imp, iff_iff_implies_and_implies]

theorem run_congr (e f : A → Bool) (p : Circuit A) (h : ∀ a ∈ Wires p, e a = f a) :
    RunBits e p = RunBits f p := by
  induction p with
  | truth => rfl
  | atom a => exact h a (by simp [Wires])
  | neg _ ih => rw [RunBits,RunBits,ih h]
  | both _ _ ih jh =>
    simp only [Wires,List.mem_append] at h
    rw [RunBits,RunBits,ih (fun z hz => h z (Or.inl hz)),jh (fun z hz => h z (Or.inr hz))]

def BitSearch [DecidableEq A] (p : Circuit A) : Bool :=
  (Wires p).sublists.any (fun l => RunBits (fun a => decide (a ∈ l)) p)

theorem bit_search [DecidableEq A] (p : Circuit A) :
    BitSearch p = true ↔ ∃ e, RunBits e p = true := by
  rw [BitSearch,List.any_eq_true]
  constructor
  · rintro ⟨l,_,h⟩
    exact ⟨_,h⟩
  rintro ⟨e,h⟩
  refine ⟨(Wires p).filter e,List.mem_sublists.mpr List.filter_sublist,?_⟩
  rw [← h]
  apply run_congr
  intro a ha
  simp [ha]

noncomputable def BitLimit {I : Type} (u : Ultrafilter I) (e : I → A → Bool) (a : A) : Bool := by
  classical
  exact decide (Mean u (fun i => e i a = true))

theorem limit_bits {I : Type} (u : Ultrafilter I) (e : I → A → Bool) (p : Circuit A) :
    RunBits (BitLimit u e) p = true ↔ Mean u (fun i => RunBits (e i) p = true) := by
  induction p with
  | truth => exact (mean_const _ _).symm
  | atom a => simp [BitLimit,RunBits]
  | neg p ih =>
    simp only [RunBits,Bool.not_eq_true']
    rw [show RunBits (BitLimit u e) p = false ↔ ¬ RunBits (BitLimit u e) p = true by simp,
      ih,← mean_neg]
    exact mean_congr _ fun _ => by simp
  | both p q ih jh =>
    simp only [RunBits,Bool.and_eq_true,ih,jh,Mean,eventually_and]

theorem finite_failure {I : Type} (p : I → Circuit A)
    (bad : ¬ ∃ e, ∀ i, RunBits e (p i) = true) :
    ∃ t : Finset I, ¬ ∃ e, ∀ i ∈ t, RunBits e (p i) = true := by
  classical
  by_contra neg
  have works (t : Finset I) : ∃ e, ∀ i ∈ t, RunBits e (p i) = true :=
    Classical.byContradiction fun h => neg ⟨t,h⟩
  choose e h using works
  let u := Ultrafilter.of (atTop : Filter (Finset I))
  apply bad
  refine ⟨BitLimit u e,fun i => (limit_bits u e (p i)).mpr ?_⟩
  have high : ∀ᶠ t in (u : Filter (Finset I)), {i} ⊆ t :=
    (eventually_ge_atTop ({i} : Finset I)).filter_mono (Ultrafilter.of_le _)
  exact high.mono fun t ht => h t i (ht (Finset.mem_singleton_self _))

def CheckPrefix {I : Type} [Encodable I] (p : I → Circuit A) : ℕ → Circuit A
  | 0 => .truth
  | n+1 => .both (CheckPrefix p n) (((Encodable.decode n : Option I).map p).getD .truth)

theorem prefix_hit {I : Type} [Encodable I] (p : I → Circuit A) (e : A → Bool)
    (n : ℕ) (h : RunBits e (CheckPrefix p n) = true) (i : I) (lt : Encodable.encode i < n) :
    RunBits e (p i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [CheckPrefix,RunBits,Bool.and_eq_true] at h
    by_cases eq : Encodable.encode i = n
    · subst n
      simpa only [Encodable.encodek,Option.map_some,Option.getD_some] using h.2
    exact ih h.1 (by omega)

theorem prefix_valid {I : Type} [Encodable I] (p : I → Circuit A) (e : A → Bool)
    (h : ∀ i, RunBits e (p i) = true) (n : ℕ) : RunBits e (CheckPrefix p n) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CheckPrefix,RunBits,Bool.and_eq_true]
    refine ⟨ih,?_⟩
    cases (Encodable.decode n : Option I) with
    | none => rfl
    | some i => exact h i

theorem finite_search {I : Type} [Encodable I] [DecidableEq A] (p : I → Circuit A) :
    (¬ ∃ e, ∀ i, RunBits e (p i) = true) ↔ ∃ n, BitSearch (CheckPrefix p n) = false := by
  classical
  constructor
  · intro h
    obtain ⟨t,bad⟩ := finite_failure p h
    refine ⟨t.sup Encodable.encode + 1,?_⟩
    apply Bool.eq_false_iff.mpr
    rw [Ne,bit_search]
    rintro ⟨e,f⟩
    exact bad ⟨e,fun i hi => prefix_hit p e _ f i (Nat.lt_succ_of_le (Finset.le_sup hi))⟩
  rintro ⟨n,b⟩ ⟨e,a⟩
  exact Bool.eq_false_iff.mp b ((bit_search _).mpr ⟨e,prefix_valid p e a n⟩)

end SparseFO
