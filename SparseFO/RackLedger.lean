module
public import SparseFO.RackFile
public import SparseFO.RackPasses

@[expose] public section
open Function Finset
namespace SparseFO

variable [PagePlan]

variable {L : ℕ → Type} [ShelfKeys L] {k m n : ℕ} {U T W Y : Type}
    [Fintype U] [Encodable U] (a : Fits L (k+1)) (R : GraphReader L T)
    (S : GraphReader (StepSymbol L T) U)
    (v : Fin n ≃ W) (G : Facts U Unit Empty W) (z : Fin (m+1) → W)

def RoundLedger (D : InputFamily L (m+1)) (r : RackOutput a (m+1)) (t : ℕ) :=
  ∃ i d, let A := UniversalSchedule a i
         let rows := paidRows A (issueBank a R S v G z i)
         let file := routedFile A 0 rows i
         IssueEvidence a R S v G z D i d ∧
         r = issueResult a R S v G z i ∧
         ExactFile (physicalHost A 0 rows) (i+1) (physicalPoint A 0 rows) file ∧
         t = issueBase a R S v G z i d + (addressVisits A 0 rows + fileEntries file)

omit [PagePlan] in
theorem order_sparse (n : ℕ) :
    NowhereDense (fun X _ => Nonempty (Fin n ≃ X)) := by
  intro r
  refine ⟨n+1,?_⟩
  rintro X E ⟨e⟩ ⟨s,c,p,d,_⟩
  have i : Injective (e.symm ∘ c) := fun x y h =>
    d _ _ (c x) (p x) (by rw [e.symm.injective h]; exact p y)
  have u := Fintype.card_le_of_injective _ i
  simp at u

theorem round_ledger (D : InputFamily L (m+1)) {H : Facts T Unit Empty Y}
    {x : Fin m → Y} {y : Option Y → W}
    (old : CorrectGraph H R (prefixReduct (openNext D)) x)
    (new : CorrectGraph G S (numericStep (openNext D) H x) y)
    (s : Simple (G.binary ())) {r : RackOutput a (m+1)} {t : ℕ}
    (run : Fired a R S v G (y ∘ Option.map x ∘ finSuccEquiv m) r t) :
    ∃ l, RoundLedger a R S v G (y ∘ Option.map x ∘ finSuccEquiv m) D r l ∧ l ≤ t := by
  obtain ⟨_,_,_,select,_⟩ := rack_halts a D
  obtain ⟨_,i,f,_⟩ := select.resolve_left (fun h => h.1.false 0)
  obtain ⟨_,_,core⟩ := issue_core a R S (order_sparse n) i one_pos
  obtain ⟨d,u,_⟩ := core m n Y W v D H x G y old new ⟨v⟩ s f
  obtain ⟨j,c,g,e,h,b⟩ := fired_file a R S v G _ run
  obtain ⟨rfl,rfl⟩ := guard_unique u.2.2.1 g
  exact ⟨_,⟨i,d,u,e,h,rfl⟩,b⟩

end SparseFO
