module
public import SparseFO.RackPrefix

@[expose] public section
open Function Finset
namespace SparseFO

variable {X : Type} {G : X → X → Prop} {b n r : ℕ}

def runCeiling (r b : ℕ) := RunBudget r b ((b + b*(1+b*(r+1)))*(b+1)+1)

theorem run_ceiling (simple : Simple G) (ban : ¬ CliqueMinor G r b)
    (d : DeletionRun G r n) : n < runCeiling r b :=
  lt_of_not_ge fun big => ban (deletion_minor d simple big)

def densityRounds (d : ℕ) := 2*(d+1)

def densityCut (d b : ℕ) :=
  let p := densityRounds d
  (2*DensityCost (b+3) p+2)^p

def densityPrice (d b : ℕ) := (densityCut d b)^2+2

theorem density_cut (d : ℕ) (simple : Simple G)
    (ban : ¬ CliqueMinor G (2^densityRounds d) b)
    (s : Finset X) (large : densityCut d b ≤ s.card) :
    (EdgeNumber G s:ℝ) < (s.card:ℝ)^(1+tolerance d) := by
  by_contra! dense
  let p := densityRounds d
  have hp : 0 < p := by unfold p densityRounds; omega
  have wide : 2 ≤ (p:ℝ)*tolerance d := by
    unfold p densityRounds tolerance
    push_cast
    apply le_of_eq
    field_simp
  obtain ⟨a,ha,size,sm⟩ := root_threshold (tolerance_range d).1 hp wide _ large
  have strict : DensityCost (b+3) p*a*s.card < EdgeNumber G s := by
    exact_mod_cast lt_of_lt_of_le sm dense
  obtain ⟨_,_,le,⟨R⟩⟩ := dyadic_subdivision (by omega) ha simple size
    (lt_of_lt_of_le strict (Nat.div_le_self _ _))
  exact ban (routes_minor R simple le (by omega))

theorem density_price (d : ℕ) (simple : Simple G)
    (ban : ¬ CliqueMinor G (2^densityRounds d) b)
    (s : Finset X) :
    (s.card:ℝ)+EdgeNumber G s ≤ densityPrice d b*((s.card:ℝ)+1)^(1+tolerance d) := by
  classical
  let N := densityCut d b
  have pos := (tolerance_range d).1
  rw [densityPrice,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  have lt : (s.card:ℝ)+1 ≤ ((s.card:ℝ)+1)^(1+tolerance d) :=
    Real.self_le_rpow_of_one_le (by simp) (by linarith)
  change _ ≤ ((N:ℝ)^2+2)*_
  by_cases le : N ≤ s.card
  · have t := (density_cut d simple ban s le).trans_le (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num)) (by positivity))
    nlinarith [mul_nonneg (sq_nonneg (N:ℝ))
      (show (0:ℝ) ≤ ((s.card:ℝ)+1)^(1+tolerance d) by positivity)]
  have q : EdgeNumber G s ≤ N^2 := by
    unfold EdgeNumber IncCount
    refine (Nat.div_le_self _ _).trans ((sum_le_sum (fun x (_ : x ∈ s) =>
      card_filter_le s (G x))).trans ?_)
    rw [sum_const,smul_eq_mul,sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have t : (EdgeNumber G s : ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast q
  nlinarith [le_mul_of_one_le_right (sq_nonneg (N:ℝ))
    (Real.one_le_rpow (show 1 ≤ (s.card:ℝ)+1 by simp)
      (show 0 ≤ 1+tolerance d by positivity))]

variable {L : ℕ → Type} [ShelfKeys L] {k m : ℕ} (a : Fits L (k+1)) (h : LadderBook L)

def prefixCeilings (r d : ℕ) :=
  let b := rackBan a (prefixBook h)
  (runCeiling r (b r),densityPrice d (b (2^densityRounds d)))

theorem prefix_ceilings {K : Structures L} (sub : ∀ X D, K X D → Nonempty X → Gamma h X D)
    (r d : ℕ) {D : InputFamily L m} (mem : PiecesOf K _ (inputFamily D)) :
    let B := prefixCeilings a h r d
    let E := (encodeInput a D).2.graph.binary ()
    ∀ (Y : Type) (F : Y → Y → Prop), Simple F → EmbeddedOutput F (addIsolate E) →
      (∀ n, DeletionRun F r n → n < B.1) ∧
      ∀ s : Finset Y, (s.card:ℝ)+EdgeNumber F s ≤ B.2*((s.card:ℝ)+1)^(1+tolerance d) := by
  rintro B E Y F simple ⟨u,v⟩
  have z := produced a _ (deck_aligned _) D
  have no (l : ℕ) : ¬ CliqueMinor F l (rackBan a (prefixBook h) l) :=
    fun bad => rack_ban a _ l (prefix_gamma h sub _ mem) z
      (isolate_minor (by unfold rackBan ShallowLimit; omega) (minor_push u.injective v bad))
  exact ⟨fun _ => run_ceiling simple (no r),density_price d simple (no _)⟩

end SparseFO
