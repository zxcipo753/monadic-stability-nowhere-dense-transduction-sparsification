module
public import SparseFO.PackingCosts

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)] {m w : ℕ}
    [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    [Fintype (L 0)] [Encodable (L 0)]
    (c : SymbolIndex L) (a : Fits L w) (x : Fin m) (D : InputFamily L m)

variable (setup : ℕ → ℕ)

def machineFile (s : List Bool) (i : ℕ) :=
  readSeats (UniversalSchedule a i) m i (machinePage c a x s i).1.out

def filingSteps (s : List Bool) (i : ℕ) :=
  packCharge (UniversalSchedule a i) m i (machinePage c a x s i).1.out

def filePlans (k : ℕ) :=
  let t := machinePlans c a setup k
  let u := fun i => packPlan (UniversalSchedule a i) i
  (t.1.plus (u k),t.2.plus (LoopBound.join fun i : Fin (k+1) => u i))

def recordedFiles (k : ℕ) :=
  let s := sourceBits D
  let i := machineIndex c a x s (legal_bits D)
  let p := filePlans c a setup k
  let S := UniversalSchedule a
  FirstPass S (inputFamily D) i ∧ i ≤ k ∧
    SeatReport (S i) c x D i (machineFile c a x s i) ∧
    SeatReport (S k) c x D k (machineFile c a x s k) ∧
    graphBill c a x setup s k + filingSteps c a x s k ≤ p.1.atSize m ∧
    runBill c a x setup s i + filingSteps c a x s i ≤ p.2.atSize m

theorem recorded_files {k : ℕ} (h : PassesAt (UniversalSchedule a) (inputFamily D) k) :
    recordedFiles c a x D setup k := by
  obtain ⟨e,b,u,v,p,q⟩ := machine_report c a x D setup h
  let i := machineIndex c a x (sourceBits D) (legal_bits D)
  exact ⟨e,b,read_seats _ _ _ _ u,read_seats _ _ _ _ v,
    loops_plus p (pack_charge _ _ _ _),loops_plus q (loops_join
      (fun j : Fin (k+1) => packPlan (UniversalSchedule a j) j)
      ⟨i,Nat.lt_succ_of_le b⟩ (pack_charge _ _ _ _))⟩

theorem recorded_total : recordedFiles c a x D setup
    (machineIndex c a x (sourceBits D) (legal_bits D)) :=
  recorded_files c a x D setup (machine_index c a x D).1

variable (h : LadderBook L) (r : ℕ)

def fileGuarantee (k : ℕ) :=
  recordedFiles c a x D setup k ∧ machineGuarantee c a x D setup h r k

theorem file_guarantee (mem : Gamma h _ (inputFamily D)) :
    fileGuarantee c a x D setup h r (Cutoff c h a) :=
  ⟨recorded_files c a x D setup (cutoff_valid c h a _ _ mem),
    machine_guarantee c a x D setup h r mem⟩

theorem file_compiler (g : LadderBook L)
    (agree : ∀ i < ReplyLimit c h a r, QueryReplies h i = QueryReplies g i) :
    let k := Cutoff c h a
    let l := Cutoff c g a
    k = l ∧ filePlans c a setup k = filePlans c a setup l ∧
    ShallowLimit c h a r k = ShallowLimit c g a r l ∧
    ∀ n (y : Fin n) (R : InputFamily L n), Gamma g _ (inputFamily R) →
      fileGuarantee c a y R setup g r k := by
  obtain ⟨eq,_,ban,z⟩ := machine_compiler c a setup h r g agree
  refine ⟨eq,congrArg (filePlans c a setup) eq,ban,?_⟩
  intro n y R t
  exact ⟨recorded_files c a y R setup (eq.symm ▸ cutoff_valid c g a _ _ t),z _ _ _ t⟩

theorem stable_recorded_files {K : Structures L} (fin : ∀ X R, K X R → Finite X)
    (low : HalfStable K) :
    ∃ (g : LadderBook L) (k : ℕ), CommonDecoder (UniversalSchedule a) k K ∧
      ∀ n (y : Fin n) (R : InputFamily L n), K _ (inputFamily R) →
        ∀ setup r, fileGuarantee c a y R setup g r k := by
  obtain ⟨g,sub⟩ := stable_envelope (half_to_bounds fin low)
  exact ⟨g,Cutoff c g a,common_decoder (cutoff_valid c g a) (fun _ _ t u => sub _ _ u t),
    fun _ y R t s d => file_guarantee c a y R s g d (sub _ _ ⟨y⟩ t)⟩

end SparseFO
