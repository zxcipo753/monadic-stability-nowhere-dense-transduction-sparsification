module
public import SparseFO.RackLimits

@[expose] public section
open Function Finset
namespace SparseFO

variable {m : ℕ} {L : ℕ → Type} {T : Type}

/-- At arity two the same slice cells can be used directly as unary
columns and repeated nullary bits. No recursive graph is requested. -/
def basePanel (D : InputFamily L (m+1)) (H : Rack T m) :
    Facts (SmallTags L T) Unit Empty (Option (Fin H.size)) :=
  let back := findSources H.point (Equiv.refl _)
  let cell := childCell numberedSlice (nextBits D) back H.ink H.link
  ⟨Sum.elim (fun r _ => cell 0 r Fin.elim0 = true)
    (fun r x => cell 1 r (fun _ => x) = true),
    fun _ => addIsolate (H.graph.binary ()), Empty.elim⟩

theorem base_panel (D : InputFamily L (m+1)) (H : Rack T m) (inj : Injective H.point) :
    basePanel D H = smallGraph (openNext D) H.graph H.point := by
  let back := findSources H.point (Equiv.refl _)
  let cell := childCell numberedSlice (nextBits D) back H.ink H.link
  have h (n) (r : StepSymbol L T n) (v : Fin n → Option (Fin H.size)) (l : n ≤ 1) :
      cell n r v = true ↔ stepModel (openNext D) H.graph H.point n r v := by
    have t := child_cell numberedSlice _ _ (next_bits D) H.graph H.point _
      (find_sources inj (Equiv.refl _)) H.ink H.link (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) r v
    rwa [same_positions _ _ l] at t
  dsimp only [basePanel,smallGraph]
  congr 1
  funext r x
  cases r with
  | inl r => exact propext (h _ r _ (by decide))
  | inr r => exact propext (h _ r _ (by decide))

theorem two_fits (a : Fits L 1) : ∀ n, L n → n ≤ 2 := by
  rintro (_|n) r
  · exact Nat.zero_le _
  exact Nat.succ_le_succ (a n r)

theorem numeric_binary (a : Fits L 1) {X Y : Type} (D : StructureOn L (Option X))
    (G : Facts T Unit Empty Y) (p : X → Y) :
    CorrectGraph (smallGraph D G p) (smallReader L T) (numericStep D G p) id := by
  have h := binary_step (two_fits a) D G p
  refine ⟨h.1,h.2.1,?_⟩
  intro n r v
  rw [h.2.2,numericStep,← slot_move]
  cases r with
  | old | color | edge => rfl
  | @cut k r J u =>
    have b := two_fits a _ r
    obtain ⟨j,t⟩ := u
    have lt := Fintype.card_lt_of_injective_not_surjective
      (Subtype.val : OldPosition J → Fin k) Subtype.val_injective (fun sur => by
        obtain ⟨i,e⟩ := sur j; exact i.property (e.symm ▸ t))
    rw [Fintype.card_fin] at lt
    rw [same_positions _ _ (Nat.le_of_lt_succ (lt.trans_le b))]

variable [ShelfKeys L] [Fintype T] [Encodable T]

@[instance_reducible] def baseInk (L : ℕ → Type) [ShelfKeys L] (T : Type)
    [Fintype T] [Encodable T] : Encodable (SmallTags L T) :=
  letI := extensionKeys L T
  letI := atEnc (StepSymbol L T) 1
  inferInstanceAs (Encodable (StepSymbol L T 0 ⊕ StepSymbol L T 1))

@[instance_reducible] def baseLabels (L : ℕ → Type) [ShelfKeys L] (T : Type)
    [Fintype T] [Encodable T] : Fintype (SmallTags L T) :=
  letI := extensionKeys L T
  letI := atKeys (StepSymbol L T) 1
  inferInstanceAs (Fintype (StepSymbol L T 0 ⊕ StepSymbol L T 1))

end SparseFO
