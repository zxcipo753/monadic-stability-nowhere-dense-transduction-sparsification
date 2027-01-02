module
public import SparseFO.RackCache

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {m n b k : ℕ} {T U W : Type}
    [Fintype U] [Encodable U] (a : Fits L (k+1))
    (R : GraphReader L T) (S : GraphReader (StepSymbol L T) U)
    (x : RackView U (m+1) n) (s : Simple x.adj)
    {v : Fin n ≃ W} {G : Facts U Unit Empty W} {z : Fin (m+1) → W}

section
variable [PagePlan]

theorem scan_ends (h : ViewOf x v G z) (layout : SliceLayout L)
    (ok : layout = numericLayout L) (r : RackOutput a (m+1)) (d : ℕ)
    (f : Fired a R S v G z r d) :
    ∃ i, ReachesOutput (scanView a R S x s layout) 0 (i+1) i ∧
      emitView a R S x s layout i = r := by
  obtain ⟨i,t,u,rfl,_⟩ := f
  rw [ok,scan_view _ _ _ _ _ h]
  obtain ⟨_,o,_⟩ := guard_reaches u
  exact ⟨i,by simpa only [Nat.sub_zero] using o,emit_view _ _ _ _ _ h i⟩

def driveView (layout : SliceLayout L) (stop : StopsAt (scanView a R S x s layout) 0) :=
  let i := runUntil (scanView a R S x s layout) 0 stop
  freezeView a R S x s layout i

theorem drive_view (h : ViewOf x v G z) (layout : SliceLayout L)
    (ok : layout = numericLayout L) (stop : StopsAt (scanView a R S x s layout) 0)
    {r : RackOutput a (m+1)} {d : ℕ} (f : Fired a R S v G z r d) :
    driveView a R S x s layout stop = r := by
  obtain ⟨i,t,e⟩ := scan_ends _ _ _ _ _ h layout ok r d f
  rw [driveView,run_until _ t,freeze_view,e]

end

def completeView (σ : MaskDeck b) (ok : AlignedMasks σ) (le : k+2 ≤ b)
    (h : ViewOf x v G z) (term : ∃ r d, Fired a R S v G z r d) :
    {r // ∃ d, Fired a R S v G z r d} := by
  let y := readLayout σ L
  have eq : y = numericLayout L := read_layout ok a le
  have stop : StopsAt (scanView a R S x s y) 0 := by
    obtain ⟨r,d,f⟩ := term
    obtain ⟨i,t,_⟩ := scan_ends a R S x s h y eq r d f
    exact ⟨_,i,t⟩
  refine ⟨driveView a R S x s y stop,?_⟩
  obtain ⟨r,d,f⟩ := term
  rw [drive_view a R S x s h _ eq stop f]
  exact ⟨d,f⟩

theorem simple_result {D : InputFamily L m} {r : RackOutput a m} (rep : Represents a D r) :
    Simple (r.2.graph.binary ()) :=
  (rack_graph (K := AtMostOrder L m) ⟨inferInstance,le_of_eq (Nat.card_fin _)⟩ rep).2

abbrev RackDriver (a : Fits L (k+1)) :=
  ∀ (m : ℕ) (D : InputFamily L m), {r // ∃ t, rackProgram k L a m D r t}

def baseDrive (a : Fits L 1) (σ : MaskDeck b) (ok : AlignedMasks σ) (le : 2 ≤ b)
    (D : InputFamily L (m+1)) (q : RackOutput a m) (rep : Represents a (dropFirst D) q)
    (term : ∃ r t, bottomRound a m D q r t) :
    {r // ∃ t, bottomRound a m D q r t} := by
  let _ := baseInk L (rackTags a q.1)
  let _ := baseLabels L (rackTags a q.1)
  have v := initial_view D q.2 (rack_read rep).1 (simple_result a rep)
  rw [← start_buffered] at v
  let R := rackReader a q.1
  let S := smallReader L (rackTags a q.1)
  let i := startBuffered D q.2
  have eq := read_layout ok (k := 0) a le
  have stop : StopsAt (scanView (k := 0) a R S i (view_simple v) (readLayout σ L)) 0 := by
    obtain ⟨r,t,d,f,_⟩ := term
    obtain ⟨j,h,_⟩ := scan_ends (k := 0) a R S i (view_simple v) v _ eq r d f
    exact ⟨_,j,h⟩
  refine ⟨driveView (k := 0) a R S i (view_simple v) _ stop,?_⟩
  obtain ⟨r,t,d,f,e⟩ := term
  rw [drive_view (k := 0) a R S i _ v _ eq stop f]
  exact ⟨t,d,f,e⟩

end SparseFO
