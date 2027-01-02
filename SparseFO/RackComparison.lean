module
public import SparseFO.RackEncoder

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {k m n : ℕ} {T U W : Type}
    [Fintype U] [Encodable U] (a : Fits L (k+1))
    (R : GraphReader L T) (S : GraphReader (StepSymbol L T) U)
    (x : RackView U (m+1) n) {v : Fin n ≃ W} {G : Facts U Unit Empty W} {z : Fin (m+1) → W}
    {p q : PagePlan}

theorem same_scan (h : ViewOf x v G z) {r s : RackOutput a (m+1)} {b c : ℕ}
    (f : @Fired L _ _ _ _ _ _ _ _ _ a R S v G z p r b)
    (g : @Fired L _ _ _ _ _ _ _ _ _ a R S v G z q s c) : r = s := by
  obtain ⟨i,u,e⟩ := @scan_ends L _ m n k T U W _ _ a R S x (view_simple h) v G z p
    h _ rfl r b f
  obtain ⟨j,t,d⟩ := @scan_ends L _ m n k T U W _ _ a R S x (view_simple h) v G z q
    h _ rfl s c g
  obtain ⟨_,rfl⟩ := output_unique u t
  exact e.symm.trans d

theorem series_comparison
    (one : ∀ m D u r s t l, Represents a (dropFirst D) u →
      @actualRound p k L _ a m D u r t → @actualRound q k L _ a m D u s l → r = s)
    {D : InputFamily L m} {r s : RackOutput a m} {t l : ℕ}
    (f : @rackProgram p k L _ a m D r t) (g : @rackProgram q k L _ a m D s l) : r = s := by
  induction m generalizing t l with
  | zero =>
    rw [@program_series _ _ _ p a,rackSeries] at f
    rw [@program_series _ _ _ q a,rackSeries] at g
    exact f.1.trans g.1.symm
  | succ n ih =>
    rw [@program_series _ _ _ p a,rackSeries] at f
    rw [@program_series _ _ _ q a,rackSeries] at g
    obtain ⟨u,b,c,h,y,_⟩ := f
    obtain ⟨v,d,e,j,w,_⟩ := g
    rw [← @program_series _ _ _ p a] at h
    rw [← @program_series _ _ _ q a] at j
    obtain rfl := ih h j
    exact one _ _ _ _ _ _ _ (@rack_sound _ _ _ _ p a _ _ _ h) y w

/-- Internal enumerations may affect the trace, but all choices give
identical indices, addresses, edges and colors, recursively. -/
theorem program_comparison {D : InputFamily L m} {r s : RackOutput a m} {t l : ℕ}
    (f : @rackProgram p k L _ a m D r t) (g : @rackProgram q k L _ a m D s l) : r = s := by
  induction k generalizing L m t l with
  | zero =>
    refine series_comparison (k := 0) a ?_ f g
    rintro m D u r s t l rep ⟨b,h,_⟩ ⟨c,j,_⟩
    let T := rackTags a u.1
    let _ := baseInk L T
    let _ := baseLabels L T
    have v := initial_view D u.2 (rack_read rep).1 (simple_result a rep)
    exact same_scan (k := 0) a _ _ _ v h j
  | succ k ih =>
    refine series_comparison a ?_ f g
    rintro m D u r s t l rep ⟨y,b,c,h,v,_⟩ ⟨z,d,e,j,w,_⟩
    let T := rackTags a u.1
    let _ := extensionKeys L T
    let A := lower_fits (T := T) a
    obtain rfl := ih A h j
    have ok := @rack_sound _ _ _ _ p A _ _ _ h
    exact same_scan a _ _ _ (returned_view y.2 _ (simple_result A ok)) v w

end SparseFO
