module
public import SparseFO.RackSubstitute

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {w m : ℕ} (a : Fits L w) (h : WiredBounds L) (d : ℕ)

theorem stream_all (x : Fin m) (R : InputFamily L m) (mem : NumericalTheory h _ (inputFamily R)) :
    let c := shelfIndex L
    let t := loadInput c x (sendInput R)
    let G := UniversalSchedule a (codeIndex c a x (sendInput R))
    ∀ s, (Finset.card s:ℝ) + EdgeNumber ((portHost G c t x).binary ()) s ≤ outputRate a h d * ((m:ℝ)+2)^(1+tolerance d) := by
  intro c t G
  let H := tapeTable t x
  have eq : SuppliedData c H = inputFamily R := load_correct c x R
  have first : FirstPass (UniversalSchedule a) (SuppliedData c H) (codeIndex c a x (sendInput R)) :=
    by rw [eq]; exact code_index c a x R
  have z := output_rate a h d (eq.symm ▸ mem) first _ (graph_simple _)
    (generated_embedding c H (generatedLayout G) (rowsRadix G m))
  unfold portHost storedTable rowArray
  rw [tape_matrix]
  exact z

theorem stream_rate (x : Fin m) (R : InputFamily L m) (mem : NumericalTheory h _ (inputFamily R)) :
    let c := shelfIndex L
    let t := loadInput c x (sendInput R)
    let G := UniversalSchedule a (codeIndex c a x (sendInput R))
    (portCount G c t x:ℝ) + portEdges G c t x ≤ outputRate a h d * ((m:ℝ)+2)^(1+tolerance d) := by
  have z := stream_all a h d x R mem univ
  rw [card_univ] at z
  exact z

def askPrice (i : ℕ) :=
  let l := finer 1 d
  queryWidth (UniversalSchedule a i) i * logPrice l * (outputRate a h l+1)

def addrPrice (i : ℕ) :=
  (4+2*Fintype.card (UniversalSchedule a i).labels)*(outputRate a h (finer 1 d)+1)^2

theorem ask_price (x : Fin m) (R : InputFamily L m) (mem : NumericalTheory h _ (inputFamily R)) :
    let c := shelfIndex L
    let i := codeIndex c a x (sendInput R)
    (prefixQueries c a x R:ℝ) ≤ askPrice a h d i*((m:ℝ)+2)^(1+tolerance d) := by
  intro c i
  let l := finer 1 d
  have u := stream_rate a h l x R mem
  have t := query_growth (tolerance_range l).1 (width_bound
    (UniversalSchedule a i) c (loadInput c x (sendInput R)) x i) u
  have e : tolerance l + tolerance l = tolerance d := by rw [half_rate,add_halves]
  rw [e] at t
  apply t.trans
  simp only [askPrice,Nat.cast_add_one,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_price l) (by positivity)) (by positivity)) (by positivity)

theorem addr_price (x : Fin m) (R : InputFamily L m) (mem : NumericalTheory h _ (inputFamily R)) :
    let c := shelfIndex L
    let i := codeIndex c a x (sendInput R)
    let G := UniversalSchedule a i
    let s := loadInput c x (sendInput R)
    ∀ q B, Responds (tapeModel c s x) (rowQuestions G) q B →
      (addressVisits G x q:ℝ) ≤ addrPrice a h d i*((m:ℝ)+2)^(2+tolerance d) := by
  intro c i G s q B t
  let l := finer 1 d
  have u := stream_rate a h l x R mem
  have z := address_square (tolerance_range l).1 (address_visits G c s x q t) u
  have e : tolerance l + tolerance l = tolerance d := by rw [half_rate,add_halves]
  rw [e] at z
  rw [addrPrice,Nat.cast_mul,Nat.cast_pow,Nat.cast_add_one]
  exact z

end SparseFO
