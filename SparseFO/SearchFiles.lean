module
public import SparseFO.TrialSearch

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w)

def searchLimit (k : ℕ) := (searchFiles c a k).plan (dataBudget L w)

variable (D : InputFamily L m)

theorem prefix_timing (k : ℕ) (h : (searchFiles c a k).hit m (dataFiles D) = true) :
    let u := dataFiles D
    let p := searchFiles c a k
    p.steps m u ≤ (searchLimit c a k).atSize m ∧
      ∀ l t, k+2 ≤ t → inspectTrials m u t (p.bytes ++ l) = imageValue m u (localImage c a k) ∧
        inspectTicks m u t (p.bytes ++ l) = p.steps m u := by
  refine ⟨trials_plan (data_space a D) _,?_⟩
  intro l t b
  obtain ⟨f,g⟩ := inspect_stops h l t (by rw [search_frames]; exact b)
  exact ⟨f.trans (search_value c a D _),g⟩

theorem search_stops (x : Fin m) (z : x.val = 0) :
    let d := dataFiles D
    let i := codeIndex c a x (sendInput D)
    let s := searchFiles c a i
    FirstPass (UniversalSchedule a) (inputFamily D) i ∧
    s.steps m d ≤ (searchLimit c a i).atSize m ∧
    ∀ t ≥ i, let q := searchFiles c a t
      PortReport (UniversalSchedule a i) c x D i (inspectTrials m d (t+2) q.bytes).reverse ∧
        inspectTicks m d (t+2) q.bytes = s.steps m d := by
  intro d i s
  have u := code_index c a x D
  obtain ⟨b,h⟩ := prefix_timing c a D i (search_hit c a D x z u.1 le_rfl)
  refine ⟨u,b,?_⟩
  intro t l
  dsimp only
  rw [files_prefix c a l]
  obtain ⟨f,g⟩ := h (tryFiles c a (t-i) (i+1)).bytes (t+2) (by omega)
  rw [f]
  exact ⟨local_word c a x D z u le_rfl,g⟩

theorem marker_stop (D : InputFamily L 0) (k : ℕ) :
    let u := dataFiles D
    let s := searchFiles c a k
    s.steps 0 u ≤ (searchLimit c a k).atSize 0 ∧
      ∀ l t, k+2 ≤ t → inspectTrials 0 u t (s.bytes ++ l) =
        false :: (dictionary (L 0)).map (emptyFlags D) ∧
        inspectTicks 0 u t (s.bytes ++ l) = s.steps 0 u := by
  have h : (searchFiles c a k).hit 0 (dataFiles D) = true := by
    rw [searchFiles,TrialTape.hit,Bool.or_eq_true,image_value]
    exact .inl rfl
  have g := prefix_timing c a D k h
  simp only [localImage,marker_image] at g
  exact g

end SparseFO
