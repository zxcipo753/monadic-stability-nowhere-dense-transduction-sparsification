module
public import SparseFO.FormulaPrinting

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)]
    (G : SchemeData L) [d : SchemeWiring G] (c : SymbolIndex L)

def trialOps := printWiring c (wireOK d.data) Empty.elim Empty.elim

def cellOps (z : OutputCell G) := printWiring c (wireCell d.data z) Empty.elim
  (fun i => ((generatedLayout G).pos i).val)

theorem trial_ops :
    installed (trialOps G c) = generatedCheck c G ∧
    (installForm (trialOps G c)).length ≤ 9*(trialOps G c).length :=
  installed_form (print_wiring _ _ _ _)

omit [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)] in
theorem cell_ops (z : OutputCell G) :
    installed (cellOps G c z) = generatedCells c G (generatedLayout G) z ∧
    (installForm (cellOps G c z)).length ≤ 9*(cellOps G c z).length :=
  installed_form (print_wiring _ _ _ _)

variable [Fintype (L 0)]

def formLoad (p : List FormOp) := (installForm p).length + (packForms p).length

omit [Fintype (PositiveSymbols L)] [Encodable (PositiveSymbols L)] [Fintype (L 0)] in
theorem form_load (p : List FormOp) {q : FormulaCode} (h : BuildsForm p q) :
    formLoad p ≤ 12*p.length := by
  rw [formLoad,(parse_forms p ⟨0,[],[]⟩).2]
  have := (installed_form h).2
  omega

def installSteps := formLoad (trialOps G c) + ∑ z, formLoad (cellOps G c z)

def installLimit := 12*(trialOps G c).length + ∑ z, 12*(cellOps G c z).length

theorem install_limit : installSteps G c ≤ installLimit G c :=
  Nat.add_le_add (form_load _ (print_wiring _ _ _ _))
    (sum_le_sum fun _ _ => form_load _ (print_wiring _ _ _ _))

variable [Fintype (SymbolSet L)] [Encodable (Σ n, L n)]
    [Encodable (L 0)] {m w : ℕ} (a : Fits L w) (x : Fin m) (D : InputFamily L m)

def installedSteps (j : ℕ) := installSteps (UniversalSchedule a j) c
def installedLimit (j : ℕ) := installLimit (UniversalSchedule a j) c

omit [Fintype (SymbolSet L)] [Encodable (L 0)] in
theorem prefix_install {i k : ℕ} (le : i ≤ k) :
    prefixSetup (installedSteps c a) i ≤ prefixSetup (installedLimit c a) k := by
  apply (prefix_setup _ le).trans
  exact sum_le_sum fun _ _ => Nat.add_le_add_right (Nat.add_le_add_right (install_limit _ _) _) _

def compilerPlans (k : ℕ) :=
  let f := (LoopBound.fixed (installedLimit c a k)).plus (pagePlan (UniversalSchedule a k) c w k)
  let s := (LoopBound.fixed (prefixSetup (installedLimit c a) k)).plus (searchPlan c a k)
  (f,s)

def costedPages (k : ℕ) :=
  let j := stopBit c x D a
  let S := UniversalSchedule a
  let P := compilerPlans c a k
  FirstPass S (inputFamily D) j ∧ j ≤ k ∧
    PortReport (S j) c x D j (PageResult c x D a j) ∧
    PortReport (S k) c x D k (PageResult c x D a k) ∧
    installedSteps c a k + (pageProgram (S k) c x k).length ≤ P.1.atSize m ∧
    prefixSetup (installedSteps c a) j + SearchPulses c x D a ≤ P.2.atSize m

theorem costed_pages {k : ℕ} (p : PassesAt (UniversalSchedule a) (inputFamily D) k) :
    costedPages c a x D k := by
  obtain ⟨first,search,work⟩ := search_pulses c x D a p
  have le := first.2 k p
  have f := (page_run (UniversalSchedule a k) c x D a k).2.2
  exact ⟨first,le,search,f.1,
    loops_plus ((install_limit _ _).trans (loops_fixed _ _)) f.2,
    loops_plus ((prefix_install c a le).trans (loops_fixed _ _)) work⟩

variable (h : LadderBook L) (r : ℕ)

def publishedPages (k : ℕ) :=
  costedPages c a x D k ∧ Published c a x D h r k k ∧
    Published c a x D h r k (stopBit c x D a)

theorem published_pages (mem : Gamma h _ (inputFamily D)) :
    publishedPages c a x D h r (Cutoff c h a) := by
  have p := cutoff_valid c h a _ _ mem
  have g := costed_pages c a x D p
  exact ⟨g,published_file c a x D h r mem le_rfl p,
    published_file c a x D h r mem g.2.1 g.1.1⟩

theorem compiled_pages (g : LadderBook L)
    (agree : ∀ i < ReplyLimit c h a r, QueryReplies h i = QueryReplies g i) :
    let k := Cutoff c h a
    let l := Cutoff c g a
    k = l ∧ compilerPlans c a k = compilerPlans c a l ∧
    ShallowLimit c h a r k = ShallowLimit c g a r l ∧
    ∀ n (y : Fin n) (R : InputFamily L n), Gamma g _ (inputFamily R) →
      publishedPages c a y R g r k := by
  obtain ⟨eq,ban⟩ := certificate_replay c h a r g agree
  exact ⟨eq,congrArg (compilerPlans c a) eq,ban,
    fun _ y R t => eq.symm ▸ published_pages c a y R g r t⟩

theorem stable_pages {K : Structures L} (fin : ∀ X D, K X D → Finite X) (low : HalfStable K) :
    ∃ (g : LadderBook L) (k : ℕ), CommonDecoder (UniversalSchedule a) k K ∧
      ∀ n (y : Fin n) (R : InputFamily L n), K _ (inputFamily R) →
        ∀ d, publishedPages c a y R g d k := by
  obtain ⟨g,sub⟩ := stable_envelope (half_to_bounds fin low)
  exact ⟨g,Cutoff c g a,common_decoder (cutoff_valid c g a) (fun _ _ t u => sub _ _ u t),
    fun _ y R t d => published_pages c a y R g d (sub _ _ ⟨y⟩ t)⟩

end SparseFO
