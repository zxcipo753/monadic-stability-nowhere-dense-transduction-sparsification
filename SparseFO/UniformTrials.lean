module
public import SparseFO.FeedSchedule
public import SparseFO.TrialMill

@[expose] public section
open Function Finset
namespace SparseFO


variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w)

def forgeBoth (i : ℕ) (x : Installer L) : Forge × Forge :=
  letI := x.2
  ((guardTree c x.1).code,(pageTree x.1 c i).code)

theorem forged_pair (i : ℕ) (x : Installer L) :
    letI := x.2
    let z := forgeBoth c i x
    (z.1.tree,z.2.tree) = (testProg c (generatedCheck c x.1),pageProg x.1 c i) :=
  letI := x.2
  Prod.ext (guardTree c x.1).ok (pageTree x.1 c i).ok

variable [ReadableKey (Σ n, L n)]

def uniformMill : TrialMill where
  zero := .emit (.op .eq .size (.lit 0)) (markerTree L).code
  next i := .parse (readSchedule a i).code (forgeBoth c i)

theorem uniform_pair : (uniformMill c a).pair = requestTrial c a := by
  funext i
  cases i with
  | zero => exact Prod.ext rfl (markerTree L).ok
  | succ i =>
    change (MillCase.parse (readSchedule a i).code (forgeBoth c i)).pair = _
    rw [MillCase.pair,(readSchedule a i).ok]
    exact forged_pair c i ⟨_,wireSchedule a i⟩

theorem uniform_trials (i t : ℕ) (z : Prog × Prog) :
    TrialRun ((uniformMill c a).start i) t z ↔
      t = (uniformMill c a).moves i ∧ z = requestTrial c a i := by
  rw [← uniform_pair]
  constructor
  · intro h
    obtain ⟨u,v⟩ := trial_deterministic h
    exact ⟨u.symm,v.symm⟩
  rintro ⟨rfl,rfl⟩
  exact trial_run _ _

theorem mill_stops (D : InputFamily L m) :
    StopsAt (advanceTrial (uniformMill c a).pair m (dataFiles D)) 0 := by
  rw [uniform_pair]
  exact request_stops c a D

def millSearch (D : InputFamily L m) :=
  runSearch (uniformMill c a).pair m (dataFiles D) (mill_stops c a D)

def millTime (D : InputFamily L m) :=
  searchWork (uniformMill c a).moves (uniformMill c a).pair m (dataFiles D) (mill_stops c a D)

theorem mill_search (D : InputFamily L m) :
    millSearch c a D = onlineSearch c a D ∧
    millTime c a D = onlineTime c a (uniformMill c a).moves D := by
  unfold millSearch millTime
  generalize_proofs u
  revert u
  rw [uniform_pair]
  exact fun _ => ⟨rfl,rfl⟩

end SparseFO
