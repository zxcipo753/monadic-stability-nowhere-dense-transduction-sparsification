module
public import SparseFO.ZPrefixCharge

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (L 0)] [Encodable (L 0)] [Fintype (SymbolSet L)]
    [Encodable (Σ n, L n)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w : ℕ} (a : Fits L w) (setup : ℕ → ℕ) {m : ℕ}
    (x : Fin m) (R : InputFamily L m) (h : LadderBook L) (r : ℕ)

def Published (k i : ℕ) :=
  let S := UniversalSchedule a
  let G := S i
  let t := loadInput c x (sendInput R)
  let F := portHost G c t x
  let P := portPoint G c t x
  ∃ le : i ≤ k,
    ExactFile F (i+1) P (emitFile G c t x i) ∧
    CorrectGraph (FlagHost (S := fun j : Fin (k+2) => SchemeColors (WithEmpty S j))
      ⟨i+1,by omega⟩ F Vertex.marker) (SharedReader (WithEmpty S) (k+1)) (inputFamily R) P ∧
    Simple (F.binary ()) ∧ ¬ CliqueMinor (F.binary ()) r (ShallowLimit c h a r k)

theorem published_file (mem : Gamma h _ (inputFamily R)) {k i : ℕ} (le : i ≤ k)
    (ok : PassesAt (UniversalSchedule a) (inputFamily R) i) : Published c a x R h r k i := by
  let S := UniversalSchedule a
  let t := loadInput c x (sendInput R)
  let z : Fin (k+2) := ⟨i+1,by omega⟩
  have eq : SuppliedData c (tapeTable t x) = inputFamily R := load_correct c x R
  have p : PassesAt S (SuppliedData c (tapeTable t x)) i := eq.symm ▸ ok
  obtain ⟨u,v,b⟩ := radix_correct (S i) c t x ((local_ok _ _).mp p)
    (shallow_valid c h a r k (eq.symm ▸ mem) le p)
  rw [eq] at u
  refine ⟨le,emit_file _ _ _ _ _,?_,v,b⟩
  exact guarded_reader (S := fun j : Fin (k+2) => SchemeColors (WithEmpty S j))
    (List.finRange (k+2)) z (List.mem_finRange z) (portHost (S i) c t x) Vertex.marker
    (fun j => LocalReader (WithEmpty S j).desc) u

def BothRuns (k : ℕ) :=
  let D := sendInput R
  let j := codeIndex c a x D
  PassesAt (UniversalSchedule a) (inputFamily R) k ∧
  FirstPass (UniversalSchedule a) (inputFamily R) j ∧
  Published c a x R h r k k ∧ Published c a x R h r k j ∧
  fixedCharge c a setup x D k ≤ (fixedPlan c a setup k).atSize m ∧
  directCharge c a setup x D ≤ (directPlan c a setup k).atSize m

theorem both_runs (mem : Gamma h _ (inputFamily R)) :
    BothRuns c a setup x R h r (Cutoff c h a) := by
  have p := cutoff_valid c h a _ _ mem
  have f := code_index c a x R
  exact ⟨p,f,published_file c a x R h r mem le_rfl p,
    published_file c a x R h r mem (f.2 _ p) f.1,fixed_charge c a setup x R _,
    direct_charge c a setup x R _ p⟩

def runReport :=
  let k := Cutoff c h a
  (k,ShallowLimit c h a r k,fixedPlan c a setup k,directPlan c a setup k)

omit [Fintype (SymbolSet L)] in
theorem marker_contract (k : ℕ) (f : L 0 → Bool) :
    let S := UniversalSchedule a
    let F := GraphHost (ReadBits (noRows (S 0) f))
    ExactFile F 0 Fin.elim0 (markerFile (S 0) f) ∧
    CorrectGraph (FlagHost (S := fun j : Fin (k+2) => SchemeColors (WithEmpty S j)) 0 F
      Vertex.marker) (SharedReader (WithEmpty S) (k+1)) (emptyInput f) Empty.elim ∧
    Simple (F.binary ()) ∧ ¬ CliqueMinor (F.binary ()) r 2 :=
  ⟨marker_file _ _,generated_empty _ _ _ _⟩

theorem report_replay (g : LadderBook L)
    (agree : ∀ i < ReplyLimit c h a r, QueryReplies h i = QueryReplies g i) :
    runReport c a setup h r = runReport c a setup g r ∧
    ∀ n (y : Fin n) (D : InputFamily L n), Gamma g _ (inputFamily D) →
      BothRuns c a setup y D g r (Cutoff c h a) := by
  obtain ⟨eq,ban⟩ := certificate_replay c h a r g agree
  constructor
  · unfold runReport; dsimp only; rw [ban,eq]
  rw [eq]
  exact fun _ y D => both_runs c a setup y D g r

theorem stable_files {K : Structures L} (fin : ∀ X D, K X D → Finite X) (low : HalfStable K) :
    ∃ (g : LadderBook L) (k : ℕ), CommonDecoder (UniversalSchedule a) k K ∧
      ∀ n (y : Fin n) (D : InputFamily L n), K _ (inputFamily D) →
        ∀ d, BothRuns c a setup y D g d k := by
  obtain ⟨g,sub⟩ := stable_envelope (half_to_bounds fin low)
  exact ⟨g,Cutoff c g a,common_decoder (cutoff_valid c g a) (fun _ _ t u => sub _ _ u t),
    fun _ y D t d => both_runs c a setup y D g d (sub _ _ ⟨y⟩ t)⟩

end SparseFO
