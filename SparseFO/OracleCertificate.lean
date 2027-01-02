module
public import SparseFO.EffectiveCompiler
public import SparseFO.TransductionCovers

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Encodable (Σ n, L n)] [Fintype (PositiveSymbols L)]
    [Encodable (PositiveSymbols L)] (c : SymbolIndex L) (h : LadderBook L)
    {w : ℕ} (a : Fits L w) (r : ℕ)

def ShallowLimit (k : ℕ) :=
  (range (k+1)).sup (fun i => MinorLimit c h (UniversalSchedule a i) r) + 2

def ReplyLimit :=
  max (StageLimit (stopCode c h _ (cutoff_exists c h a)))
    ((range (Cutoff c h a + 1)).sup fun i => StageLimit
      (stopCode c h _ (minor_search_exists c h (UniversalSchedule a i) r)))

theorem certificate_replay (g : LadderBook L)
    (same : ∀ i < ReplyLimit c h a r, QueryReplies h i = QueryReplies g i) :
    Cutoff c h a = Cutoff c g a ∧
    ShallowLimit c h a r (Cutoff c h a) = ShallowLimit c g a r (Cutoff c g a) := by
  have eq : Cutoff c h a = Cutoff c g a :=
    (result_replay c h _ (cutoff_exists c h a) g (cutoff_exists c g a)
      (fun i t => same i (lt_of_lt_of_le t (le_max_left _ _)))).2
  refine ⟨eq,?_⟩
  rw [← eq]
  unfold ShallowLimit
  apply congrArg (· + 2)
  apply Finset.sup_congr rfl
  intro i hi
  apply (result_replay c h _ (minor_search_exists c h (UniversalSchedule a i) r)
    g (minor_search_exists c g (UniversalSchedule a i) r) ?_).2
  exact fun j lt => same j (lt_of_lt_of_le lt (le_trans
    (le_sup (f := fun l => StageLimit (stopCode c h _
      (minor_search_exists c h (UniversalSchedule a l) r))) hi) (le_max_right _ _)))

theorem shallow_valid (k : ℕ) {X : Type} {D : StructureOn L X} (m : Gamma h X D)
    {i : ℕ} (le : i ≤ k) (p : PassesAt (UniversalSchedule a) D i) :
    ¬ CliqueMinor ((BuiltHost (UniversalSchedule a i).desc D).binary ()) r
      (ShallowLimit c h a r k) :=
  fun bad => limit_valid c h (UniversalSchedule a i) r X D m p
    (minor_order (Nat.add_le_add_right (le_sup
      (f := fun j => MinorLimit c h (UniversalSchedule a j) r)
      (mem_range.mpr (Nat.lt_succ_of_le le))) 2) bad)

theorem executable_decoder [Finite (L 0)] :
    (∀ X D, Gamma h X D → PassesAt (UniversalSchedule a) D (Cutoff c h a)) ∧
    (∀ K : Structures L, (∀ X D, K X D → Nonempty X → Gamma h X D) →
      CommonDecoder (UniversalSchedule a) (Cutoff c h a) K) ∧
    (∀ g, (∀ i < ReplyLimit c h a r, QueryReplies h i = QueryReplies g i) →
      Cutoff c h a = Cutoff c g a ∧
      ShallowLimit c h a r (Cutoff c h a) = ShallowLimit c g a r (Cutoff c g a)) ∧
    ∀ X D, Gamma h X D → ∀ i ≤ Cutoff c h a, PassesAt (UniversalSchedule a) D i →
      ¬ CliqueMinor ((BuiltHost (UniversalSchedule a i).desc D).binary ()) r
        (ShallowLimit c h a r (Cutoff c h a)) :=
  ⟨cutoff_valid c h a,fun _ => common_decoder (cutoff_valid c h a),certificate_replay c h a r,
    fun _ _ m _ le => shallow_valid c h a r _ m le⟩

end SparseFO
