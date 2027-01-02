module
public import SparseFO.WordSearch
public import SparseFO.OracleOutput

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Fintype (L 0)] [Encodable (L 0)] [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (c : SymbolIndex L) {w m : ℕ} (a : Fits L w)

def ImageGuarantee (h : LadderBook L) (r k : ℕ) (D : InputFamily L m) :=
  let S := UniversalSchedule a
  let U := dataFiles D
  let F := fixedImage c a k
  let T := localImage c a k
  fileTime m U F ≤ (imageLimits c a k).1.atSize m ∧
  fileTime m U T ≤ (imageLimits c a k).2.atSize m ∧
  ∀ x : Fin m, x.val = 0 →
    PortReport (S k) c x D k (imageValue m U F).reverse ∧ Published c a x D h r k k ∧
    ∃ i ≤ k, FirstPass S (inputFamily D) i ∧
      PortReport (S i) c x D i (imageValue m U T).reverse ∧ Published c a x D h r k i

variable (h : LadderBook L) (r : ℕ)

theorem image_guarantee (D : InputFamily L m) (mem : Gamma h _ (inputFamily D)) :
    ImageGuarantee c a h r (Cutoff c h a) D := by
  let k := Cutoff c h a
  obtain ⟨u,v⟩ := image_prices c a D k
  refine ⟨u,v,?_⟩
  intro x e
  have pass := cutoff_valid c h a _ _ mem
  obtain ⟨i,ok,next⟩ := all_images c a x D e
  have le := ok.2 k pass
  exact ⟨fixed_word c a x D e k,published_file c a x D h r mem le_rfl pass,
    i,le,ok,next k le,published_file c a x D h r mem le ok.1⟩

theorem empty_images (k : ℕ) (D : InputFamily L 0) :
    let S := UniversalSchedule a
    let U := dataFiles D
    let F := fixedImage c a k
    let T := localImage c a k
    let bits := emptyFlags D
    let ans := false :: (dictionary (L 0)).map bits
    let H := GraphHost (ReadBits (noRows (S 0) bits))
    fileTime 0 U F ≤ (imageLimits c a k).1.atSize 0 ∧
    fileTime 0 U T ≤ (imageLimits c a k).2.atSize 0 ∧
    imageValue 0 U F = ans ∧ imageValue 0 U T = ans ∧
    (∀ u, u ∈ dictionary (L 0) ∧ (bits u = true ↔ inputFamily D 0 u Fin.elim0)) ∧
    CorrectGraph (FlagHost (S := fun j : Fin (k+2) => SchemeColors (WithEmpty S j)) 0 H
      Vertex.marker) (SharedReader (WithEmpty S) (k+1)) (emptyInput bits) Empty.elim ∧
    Simple (H.binary ()) ∧ ¬ CliqueMinor (H.binary ()) r 2 := by
  obtain ⟨u,v⟩ := image_prices c a D k
  exact ⟨u,v,marker_image _ D,marker_image _ D,fun y => ⟨dictionary_full _,(zero_test D y).2⟩,
    generated_empty (UniversalSchedule a) k (emptyFlags D) r⟩

theorem stable_images {K : Structures L} (fin : ∀ X D, K X D → Finite X) (low : HalfStable K) :
    ∃ (g : LadderBook L) (k : ℕ), CommonDecoder (UniversalSchedule a) k K ∧
      ∀ n (D : InputFamily L n), K _ (inputFamily D) → 0 < n →
        ∀ b, ImageGuarantee c a g b k D := by
  obtain ⟨g,sub⟩ := stable_envelope (half_to_bounds fin low)
  exact ⟨g,Cutoff c g a,common_decoder (cutoff_valid c g a) (fun _ _ t p => sub _ _ p t),
    fun _ D mem t b => image_guarantee c a g b D (sub _ _ ⟨⟨0,t⟩⟩ mem)⟩

end SparseFO
