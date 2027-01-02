module
public import SparseFO.RackCorePrice

@[expose] public section
open Function Finset
namespace SparseFO

theorem rate_step (k d : ℕ) :
    tolerance (nextPrecision k d) = innerSlack k (tolerance d) := next_precision k d

theorem rate_power (C k d : ℕ) :
    (C:ℝ)^((k:ℝ)+tolerance d) ≤ (↑((C+1)^(k+1):ℕ):ℝ) := by
  rw [Nat.cast_pow,Nat.cast_add_one,← Real.rpow_natCast,Nat.cast_add_one]
  apply (Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ C)
    (by linarith : (C:ℝ) ≤ C+1) (by have := (tolerance_range d).1; positivity :
      0 ≤ (k:ℝ)+tolerance d)).trans
  exact Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith [(tolerance_range d).2])

def rateSub (k C D : ℕ) := D*(C+1)^(k+1)

theorem rate_sub {k C D : ℕ} {x y n : ℝ} (d : ℕ) (bp : 1 ≤ k) (a : 1 ≤ n) (r : 0 ≤ x)
    (v : x ≤ C * n^(1+tolerance (nextPrecision k d)))
    (e : y ≤ D * x^((k:ℝ)+tolerance (nextPrecision k d))) :
    y ≤ rateSub k C D * n^((k:ℝ)+tolerance d) := by
  have b : 1 ≤ (k:ℝ) := by exact_mod_cast bp
  have p := (tolerance_range (nextPrecision k d)).1
  have step : (1+tolerance (nextPrecision k d))*((k:ℝ)+tolerance (nextPrecision k d)) ≤
      k+tolerance d := by
    rw [rate_step]
    exact (inner_slack b (tolerance_range d).1).2 _ b le_rfl
  apply (host_substitution (Nat.cast_nonneg C) (Nat.cast_nonneg D) p b step a r v e).trans
  rw [rateSub,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rate_power _ _ _) (by positivity)) (by have : 0 ≤ n := by linarith
                                                                       positivity)

variable {L : ℕ → Type} [ShelfKeys L] {w : ℕ} (a : Fits L w) (h : WiredBounds L) (d : ℕ)

def vertexQuote (i : ℕ) :=
  vertexPrice (rackWiring a i).data h d

def vertexRate := ∑ i ∈ Icc 0 (cutNumber a h+1), vertexQuote a h d i

theorem vertex_rate {X : Type} [Finite X] {D : StructureOn L X} {i : ℕ}
    (mem : Nonempty X → NumericalTheory h X D) (sel : Selected (UniversalSchedule a) D i) :
    (Nat.card (SchemeVertex (WithEmpty (UniversalSchedule a) i) D):ℝ)+3 ≤
      vertexRate a h d * ((Nat.card X:ℝ)+2)^(1+tolerance d) := by
  have le := selected_number a h mem sel
  have t : vertexQuote a h d i ≤ vertexRate a h d :=
    single_le_sum (f := vertexQuote a h d) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨Nat.zero_le _,le⟩)
  apply (vertex_price (rackWiring a i).data h d D mem (selected_sort sel)).trans
  exact mul_le_mul (Nat.cast_le.mpr t) (Real.rpow_le_rpow (by positivity)
    (by linarith) (by have := (tolerance_range d).1; positivity)) (by positivity) (by positivity)

def outputRate :=
  let l := nextPrecision 1 d
  rateSub 1 (vertexRate a h l) (densityPrice l (banNumber a h (2^densityRounds l)))

theorem output_rate {m : ℕ} {D : StructureOn L (Fin m)} {i : ℕ}
    (mem : NumericalTheory h _ D) (first : FirstPass (UniversalSchedule a) D i)
    {Y : Type} (E : Y → Y → Prop) (s : Simple E)
    (emb : EmbeddedOutput E ((BuiltHost (UniversalSchedule a i).desc D).binary ())) (u : Finset Y) :
    (u.card:ℝ)+EdgeNumber E u ≤ outputRate a h d*((m:ℝ)+2)^(1+tolerance d) := by
  let l := nextPrecision 1 d
  let r := 2^densityRounds l
  obtain ⟨f,keep⟩ := emb
  have le : i ≤ cutNumber a h := first.2 _ (cut_number a h mem)
  have ban : ¬ CliqueMinor E r (banNumber a h r) :=
    fun bad => minor_number h (UniversalSchedule a i) r mem first.1
      (minor_order (Nat.add_le_add_right (le_sup
        (f := fun j => minorNumber h (UniversalSchedule a j) r)
        (mem_range.mpr (Nat.lt_succ_of_le le))) 2) (minor_push f.injective keep bad))
  have sel : Selected (UniversalSchedule a) D (i+1) := .inr ⟨mem.1,i,first,rfl⟩
  have t := vertex_rate a h l (fun _ => mem) sel
  rw [Nat.card_fin] at t
  let _ := finite_host (UniversalSchedule a i).desc D
  have sz : u.card ≤ Nat.card (SchemeVertex (WithEmpty (UniversalSchedule a) (i+1)) D) :=
    by
      have z := Nat.card_le_card_of_injective (fun i : ↥u => f i.val)
        (f.injective.comp Subtype.val_injective)
      rw [Nat.card_eq_fintype_card,Fintype.card_coe] at z
      exact z
  have v : (u.card:ℝ)+1 ≤ vertexRate a h l*((m:ℝ)+2)^(1+tolerance l) :=
    le_trans (add_le_add (Nat.cast_le.mpr sz) (by norm_num : (1:ℝ) ≤ 3)) t
  simpa only [Nat.cast_one,outputRate,r,l] using rate_sub (k := 1) (D := densityPrice l (banNumber a h r)) d le_rfl
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity) v (by rw [Nat.cast_one]; exact density_price l s ban u)

end SparseFO
