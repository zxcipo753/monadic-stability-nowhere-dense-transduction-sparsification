module
public import SparseFO.SyntaxColumns

@[expose] public section
open Function Finset
namespace SparseFO


variable {P : Type} {q Q i z l h : ℕ} {F : GTest P} {U : Finset ℕ} {u : Bool}

def localJob (s : LocalEngine Q l h) (engine : LocalJobs s)
    (t : LocalScript Q (AtSlot u i) (Full F)) : FormJob (compileLocal s t) := by
  letI := t.finite
  letI := t.comparison
  unfold compileLocal
  exact FormJob.map (FormJob.table (v := fun j => compileLeaf s (t.leaves j))
    (fun j => leafJob s engine (t.leaves j))) (fun y => compileJoin (F := fun G x => Full F G (fun _ => x)) (u := u) (fun j G x => Full (t.leaves j).body G (fun _ => x))
    y t.table (by
      intro A x m v e
      exact t.law A (fun _ => x) (by intro j hj; cases u <;> simp [AtSlot] at hj; exact m rfl) v e))

def formAll {I : Type} [Fintype I] [DecidableEq I] {f : I → Answer P}
    (a : ∀ i, LocalScript q U (f i)) (g : ∀ i, FormJob (a i)) :
    FormJob (scriptAll a) := (FormJob.table g).map scriptAll

def existentialJob (free : z ∉ U) (t : LocalScript q (insert z U) (Full F)) :
    FormJob (existentialScript free t) := by
  letI := t.finite
  letI := t.comparison
  let T := fun i => forgetLeaf (t.leaves i)
  let f := fun v : t.index → Bool => fun (G : Canvas P) a =>
    t.table v = true ∧ ScanUnchangedBits T (signVector v) G a ∧
      Full (Quantify z ((ScanActiveFamily T (signVector v)).part U)) G a
  let each : ∀ v, LocalScript (q+1) U (f v) := fun v =>
    scriptAnd (scriptConst _) (scriptAnd (inactiveScript t.leaves v)
      (witnessScript free _ (activeScript t.leaves v)))
  have job : ∀ v, FormJob (each v) := fun v =>
    FormJob.pair (.record (scriptConst _))
      (FormJob.pair (.record (inactiveScript t.leaves v))
        (.record (witnessScript free _ (activeScript t.leaves v))) scriptAnd) scriptAnd
  have law : ∀ G a, InGround G a U → ((∃ v, f v G a) ↔ Full (Quantify z F) G a) := by
    intro G a m
    classical
    constructor
    · rintro ⟨v,yes,ind,x,mx,hit⟩
      have e := (scan_vector_matches T (signVector v) G a x).mp ⟨ind,hit⟩
      exact ⟨x,mx,(t.law G _ (updated_ground m Subset.rfl z mx) v
        (fun i => iff_of_eq (congrFun e.symm i))).mp yes⟩
    rintro ⟨x,mx,hit⟩
    let v := fun i => decide (Full (T i).body G (update a z x))
    have e : (fun i => Full (T i).body G (update a z x)) = signVector v :=
      funext fun i => propext decide_eq_true_iff.symm
    obtain ⟨ind,act⟩ := (scan_vector_matches T (signVector v) G a x).mpr e
    exact ⟨v,(t.law G _ (updated_ground m Subset.rfl z mx) v
      (fun _ => decide_eq_true_iff)).mpr hit,ind,x,mx,act⟩
  exact (FormJob.table (v := each) job).map (fun y => scriptConvert (scriptSome (f := f) y) law)

def localizeJob : {q : ℕ} → {U : Finset ℕ} → {F : GTest P} →
    (t : TestScript ColorSource q U F) → FormJob (localizeScript t)
  | _,_,_,.eq => .record _
  | _,_,_,.adj => .record _
  | _,_,_,.dist _ => .record _
  | _,_,_,.mark _ => .record _
  | _,_,_,.neg t => (localizeJob t).map scriptNot
  | _,_,_,@TestScript.all _ _ _ _ I _ _ f t =>
    formAll (f := fun i => Full (f i)) (fun i => localizeScript (t i)) (fun i => localizeJob (t i))
  | _,_,_,.ex h t => .call (existentialScript h) (localizeJob t) (existentialJob h)
  | _,_,_,.enlarge h t => (localizeJob t).map (fun x => scriptWider x h)

def testJob (s : LocalEngine Q l h) (engine : LocalJobs s)
    (t : TestScript ColorSource Q (AtSlot u i) F) : FormJob (compileTest s t) :=
  .call (compileLocal s) (localizeJob t) (localJob s engine)

end SparseFO
