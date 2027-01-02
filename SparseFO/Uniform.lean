module
public import SparseFO.Rank
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Fintype.Pi

public section
open Filter
namespace SparseFO

variable {W Z : Type*} {n d : ℕ}

/-- A row-limit profile has a finite truth table indexed by a finite set of rows. -/
def TruthTable (W : Type*) := Σ s : Finset W, Set (↥s → Prop)

def ReadTable (D : W → Z → Prop) (a : TruthTable W) (z : Z) :=
  (fun i : ↥a.1 => D i.val z) ∈ a.2

theorem limit_table {D : W → Z → Prop} (low : ¬ Ladder D n) (P : Ultrafilter W) :
    ∃ a : TruthTable W, ∀ z, ReadTable D a z ↔ ∀ᶠ w in (P : Filter W), D w z := by
  obtain ⟨s,h⟩ := limit_finite low P
  refine ⟨⟨s,{u | ∃ z, (∀ᶠ w in (P : Filter W), D w z) ∧ ∀ i : ↥s, u i ↔ D i.val z}⟩,?_⟩
  intro z
  constructor
  · rintro ⟨y,hy,e⟩
    exact (h z y (fun w hw => e ⟨w,hw⟩)).mpr hy
  · exact fun hz => ⟨z,hz,fun _ => Iff.rfl⟩

/-- Every binary answer stream can be followed down a finite complete tree.
A query at level i may depend only on answers strictly before i. -/
theorem tree_queries {D : W → Z → Prop} {S : W → Prop} [Nonempty Z] (h : Tree D d S) :
    ∃ (r : Set ℕ → W) (q : ℕ → Set ℕ → Z), (∀ a, S (r a)) ∧
      ∀ a b i, i < d → (∀ j, j < i → (j ∈ a ↔ j ∈ b)) →
        (D (r a) (q i b) ↔ i ∈ a) := by
  classical
  induction d generalizing S with
  | zero =>
    obtain ⟨w,hw⟩ := h
    obtain ⟨z⟩ := ‹Nonempty Z›
    exact ⟨fun _ => w,fun _ _ => z,fun _ => hw,fun _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ d ih =>
    obtain ⟨z,l,r⟩ := h
    obtain ⟨u,p,hu,hp⟩ := ih l
    obtain ⟨v,q,hv,hq⟩ := ih r
    let tail := fun a : Set ℕ => {j : ℕ | j+1 ∈ a}
    let row := fun a : Set ℕ => if 0 ∈ a then u (tail a) else v (tail a)
    let ask : ℕ → Set ℕ → Z := fun i b => Nat.casesOn (motive := fun _ => Z) i z
      (fun j => if 0 ∈ b then p j (tail b) else q j (tail b))
    refine ⟨row,ask,?_,?_⟩
    · intro a
      unfold row
      split
      · exact (hu _).1
      · exact (hv _).1
    intro a b i hi prev
    cases i with
    | zero =>
      change D (row a) z ↔ 0 ∈ a
      by_cases e : 0 ∈ a
      · simpa [row,e] using (hu (tail a)).2
      · simpa [row,e] using (hv (tail a)).2
    | succ i =>
      have eq := prev 0 (by omega)
      have past (j : ℕ) (hj : j < i) : j ∈ tail a ↔ j ∈ tail b := prev _ (Nat.succ_lt_succ hj)
      by_cases e : 0 ∈ a
      · simpa [row,ask,e,eq.mp e,tail] using hp (tail a) (tail b) i (by omega) past
      · simpa [row,ask,e,mt eq.mpr e,tail] using hq (tail a) (tail b) i (by omega) past

abbrev Node := ℕ × Finset ℕ

def Agrees (a b : Finset ℕ) (i : ℕ) := ∀ j, j < i → (j ∈ a ↔ j ∈ b)

theorem no_infinite_queries (D : Finset ℕ → Node → Prop) (low : ¬ Ladder D n)
    (h : ∀ a b i, Agrees a b i → (D a (i,b) ↔ i ∈ a)) : False := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let init := fun (p : Set ℕ) (k : ℕ) => (Finset.range k).filter (· ∈ p)
  choose code spec using fun p => limit_table low (U.map (init p))
  have branch (p : Set ℕ) (i : ℕ) (b : Finset ℕ)
      (eq : ∀ j, j < i → (j ∈ p ↔ j ∈ b)) : ReadTable D (code p) (i,b) ↔ i ∈ p := by
    rw [spec,Ultrafilter.coe_map,eventually_map]
    have lg : ∀ᶠ k in (U : Filter ℕ), i < k :=
      (eventually_ge_atTop (i+1)).filter_mono (Ultrafilter.of_le _)
    have line (k : ℕ) (hk : i < k) : D (init p k) (i,b) ↔ i ∈ p := by
      have past : Agrees (init p k) b i := by
        intro j hj
        simpa [init,hj.trans hk] using eq j hj
      exact (h _ _ _ past).trans (by simp [init,hk])
    constructor
    · intro g
      obtain ⟨k,hk,hg⟩ := (lg.and g).exists
      exact (line k hk).mp hg
    · exact fun e => lg.mono fun k hk => (line k hk).mpr e
  have inj : Function.Injective code := by
    intro p q same
    by_contra ne
    have diff : ∃ i, ¬ (i ∈ p ↔ i ∈ q) := by
      by_contra! e
      exact ne (Set.ext e)
    let i := Nat.find diff
    have a := branch p i (init p i) (fun j hj => by simp [init,hj])
    have b := branch q i (init p i) (fun j hj => by
      have e : j ∈ p ↔ j ∈ q := not_not.mp (Nat.find_min diff hj)
      simp [init,hj,e])
    rw [same] at a
    exact (Nat.find_spec diff) (a.symm.trans b)
  let : Countable (TruthTable (Finset ℕ)) := by unfold TruthTable; infer_instance
  let : Countable (Set ℕ) := inj.countable
  obtain ⟨f,hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

/-- Uniform rank conversion used in S3.5. No common domain, vocabulary or bound on
the sizes of finite matrices is needed. -/
theorem rank_from_ladders (n : ℕ) :
    ∃ d, ∀ (W Z : Type) (D : W → Z → Prop), ¬ Ladder D n → ¬ Tree D d (fun _ => True) := by
  classical
  by_contra bad
  have data (d : ℕ) : ∃ D : Finset ℕ → Node → Prop, ¬ Ladder D n ∧
      ∀ a b i, i < d+1 → Agrees a b i → (D a (i,b) ↔ i ∈ a) := by
    have ex : ∃ (X Y : Type) (E : X → Y → Prop), ¬ Ladder E n ∧ Tree E (d+1) (fun _ => True) := by
      by_contra no
      exact bad ⟨d+1,fun X Y E h t => no ⟨X,Y,E,h,t⟩⟩
    obtain ⟨X,Y,E,low,t⟩ := ex
    let : Nonempty Y := by obtain ⟨z,_⟩ := t; exact ⟨z⟩
    obtain ⟨r,q,_,spec⟩ := tree_queries t
    refine ⟨fun a b => E (r ↑a) (q b.1 ↑b.2),?_,fun a b i => spec ↑a ↑b i⟩
    rintro ⟨a,b,e⟩
    exact low ⟨fun i => r ↑(a i),fun j => q (b j).1 ↑(b j).2,e⟩
  choose D lo ans using data
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let E := fun a b => ∀ᶠ d in (U : Filter ℕ), D d a b
  have low : ¬ Ladder E n := by
    rintro ⟨a,b,e⟩
    have simultaneous : ∀ᶠ d in (U : Filter ℕ), ∀ i j, D d (a i) (b j) ↔ i ≤ j := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      by_cases t : i ≤ j
      · exact ((e i j).mpr t : ∀ᶠ d in (U : Filter ℕ), D d (a i) (b j)).mono
          fun _ v => iff_of_true v t
      · exact (Ultrafilter.eventually_not.mpr (mt (e i j).mp t)).mono fun _ v => iff_of_false v t
    obtain ⟨d,g⟩ := simultaneous.exists
    exact lo d ⟨a,b,g⟩
  apply no_infinite_queries E low
  intro a b i agree
  have lg := (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le (atTop : Filter ℕ))
  constructor
  · intro h
    obtain ⟨d,hd,g⟩ := (lg.and h).exists
    exact (ans d a b i (by omega) agree).mp g
  · exact fun t => lg.mono fun d hd => (ans d a b i (by omega) agree).mpr t

end SparseFO
