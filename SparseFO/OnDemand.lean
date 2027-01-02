module
public import SparseFO.SearchPrices
public import SparseFO.StableTrials

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w)

def requestTrial : TrialSource
  | 0 => (.op .eq .size (.lit 0),markerProg L)
  | i+1 => (attemptProg c a i,pageProg (UniversalSchedule a i) c i)

theorem empty_test (m : ℕ) (d : BitFiles) :
    acceptsTrial (requestTrial c a) m d 0 = true ↔ m = 0 := by
  simp [acceptsTrial,read_printed,requestTrial,image_value,Prog.eval,wordValue,testHead,tally_length]

theorem trial_test (D : InputFamily L m) (x : Fin m) (z : x.val = 0) (i : ℕ) :
    acceptsTrial (requestTrial c a) m (dataFiles D) (i+1) = true ↔
      PassesAt (UniversalSchedule a) (inputFamily D) i := by
  rw [acceptsTrial,read_printed,requestTrial]
  dsimp only
  rw [image_value,attempt_prog c a x D z]

theorem least_request (D : InputFamily L m) (x : Fin m) (z : x.val = 0) :
    let i := codeIndex c a x (sendInput D)
    let b := acceptsTrial (requestTrial c a) m (dataFiles D)
    b (i+1) = true ∧ ∀ j < i+1, b j ≠ true := by
  intro i b
  have p := code_index c a x D
  refine ⟨(trial_test c a D x z i).mpr p.1,?_⟩
  rintro (_|j) l h
  · have := (empty_test c a _ _).mp h
    have := x.isLt
    omega
  have u : i ≤ j := p.2 j ((trial_test c a D x z j).mp h)
  omega

theorem request_stops (D : InputFamily L m) : StopsAt (advanceTrial (requestTrial c a) m (dataFiles D)) 0 := by
  cases m with
  | zero =>
    exact ⟨_,_,first_acceptance ((empty_test c a 0 (dataFiles D)).mpr rfl)
      (fun _ h => by omega) 0 le_rfl⟩
  | succ m =>
    obtain ⟨u,v⟩ := least_request c a D ⟨0,Nat.succ_pos _⟩ rfl
    exact ⟨_,_,first_acceptance u v 0 (Nat.zero_le _)⟩

def onlineSearch (D : InputFamily L m) :=
  runSearch (requestTrial c a) m (dataFiles D) (request_stops c a D)

def onlineTime (setup : ℕ → ℕ) (D : InputFamily L m) :=
  searchWork setup (requestTrial c a) m (dataFiles D) (request_stops c a D)

def onlinePlan (setup : ℕ → ℕ) (k : ℕ) :=
  sequentialPlan setup (requestTrial c a) (dataBudget L w) (k+2) 0

theorem online_empty (setup : ℕ → ℕ) (D : InputFamily L 0) (k : ℕ) :
    onlineSearch c a D = (0,false :: (dictionary (L 0)).map (emptyFlags D)) ∧
    onlineTime c a setup D ≤ (onlinePlan c a setup k).atSize 0 := by
  obtain ⟨v,t⟩ := search_price setup _ (data_space a D) ((empty_test c a 0 (dataFiles D)).mpr rfl)
    (fun _ h => by omega) (k+2) (by omega) (request_stops c a D)
  refine ⟨v.trans ?_,t⟩
  rw [initialAnswer,read_printed,requestTrial]
  have u := marker_image (.lit 0) D
  rw [image_value,withMarker,Prog.eval,ite_eq_left (by rfl)] at u
  dsimp only
  rw [image_value,u]

theorem online_nonempty (setup : ℕ → ℕ) (D : InputFamily L m) (x : Fin m) (z : x.val = 0)
    {k : ℕ} (l : codeIndex c a x (sendInput D) ≤ k) :
    let i := codeIndex c a x (sendInput D)
    let y := onlineSearch c a D
    y.1 = i+1 ∧ PortReport (UniversalSchedule a i) c x D i y.2.reverse ∧
      onlineTime c a setup D ≤ (onlinePlan c a setup k).atSize m := by
  obtain ⟨p,g⟩ := least_request c a D x z
  obtain ⟨v,t⟩ := search_price setup _ (data_space a D) p g (k+2) (by omega) (request_stops c a D)
  dsimp only [onlineSearch]
  rw [v,initialAnswer,read_printed,requestTrial]
  exact ⟨rfl,page_report _ _ _ _ z _,t⟩

end SparseFO
