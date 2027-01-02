module
public import SparseFO.MarkedChild

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {m k : ℕ} (c : SymbolIndex L)
    (S : ℕ → SchemeData L) (j : ℕ) [SchemeWiring (S j)] (hi : j ≤ k)
    (R : InputFamily L m) (i : Fin m)
    (s : InputTape i.val) (x : Fin i.val) (q : RowBank (S j) i.val) {B : ℝ}
    (t : Responds (tapeModel c s x) (rowQuestions (S j)) q B)

abbrev stepPalette (S : ℕ → SchemeData L) (k : ℕ) (t : Fin (k+2)) :=
  SchemeColors (WithEmpty S t)

def handoffData :=
  let f := locatedBits (channelHits (S j) x q) (sourceRow (S j) x)
  let m := MarkBit f
  let u := EdgeBit f
  markedChild (S := stepPalette S k) (handoffIndex hi) (sliceBitsFor R i)
    (physicalPoint (S j) x q) numberedSlice m u

abbrev physicalSize :=
  Fintype.card (PortKind (S j).labels)*(channelHits (S j) x q).directory.length+1

include t in
theorem physical_injection : Injective (physicalPoint (S j) x q) := by
  obtain ⟨e,_,u,_,_⟩ := routed_output (S j) c s x q t
  intro v w a
  exact real_inj (S j).desc.book (tapeModel c s x)
    (Vertex.base.inj ((u v).symm.trans ((congrArg e a).trans (u w))))

include t in
theorem physical_handoff (u : tapeModel c s x = prefixReduct (extensionData R i)) :
    let z := handoffIndex hi
    let F := BuiltHost (S j).desc (prefixReduct (extensionData R i))
    let p := LocalPoint (S j).desc (prefixReduct (extensionData R i))
    let h := FlagHost (S := stepPalette S k) z F Vertex.marker
    let f := portNumber (S j).labels (channelHits (S j) x q).directory.length
    ∃ e : Fin (physicalSize S j i x q+1) ≃ Option (Vertex (S j).labels
      (QNode (S j).desc.book (prefixReduct (extensionData R i)))),
      e ((finSuccEquiv _).symm none) = none ∧
      (∀ a, e ((finSuccEquiv _).symm (some (f (physicalPoint (S j) x q a)))) = some (p a)) ∧
      ∀ d r v, inputFamily (handoffData S j hi R i x q) d r v ↔
        stepModel (extensionData R i) h p d r (childArguments numberedSlice d r (e ∘ v)) := by
  intro z F p h f
  have h₀ := routed_output (S j) c s x q t
  rw [u] at h₀
  obtain ⟨g,b,p',y⟩ := match_slices (flag_match (A := stepPalette S k) z h₀) (extensionData R i)
  let w := (finSuccEquiv _).trans (Equiv.optionCongr f.symm)
  refine ⟨w.trans g,?_,?_,?_⟩
  · simp only [w,Equiv.trans_apply,Equiv.apply_symm_apply]
    exact b
  · intro a
    simp only [w,Equiv.trans_apply,Equiv.apply_symm_apply]
    change g (some (f.symm (f _))) = _
    rw [Equiv.symm_apply_apply]
    exact p' a
  intro d r v
  have a := physical_injection c S j i s x q t
  dsimp only [handoffData]
  have col := mark_bit (locatedBits (channelHits (S j) x q) (sourceRow (S j) x))
  have link := edge_bit (locatedBits (channelHits (S j) x q) (sourceRow (S j) x))
  rw [marked_child (S := stepPalette S k) z _ _ _ _ (slice_bits_for R i)
    (physicalHost (S j) x q) a _ _ col link,y]
  cases r <;> rfl

end
end SparseFO
