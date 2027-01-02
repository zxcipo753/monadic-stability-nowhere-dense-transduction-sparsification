module
public import SparseFO.ScriptSigns

@[expose] public section
open Function Finset
namespace SparseFO
variable {P : Type} {q z : ℕ} {U : Finset ℕ} {F : GTest P}

/-- Enumerate Boolean vectors on the child leaves. In each branch
separate the tests independent of the new variable from its local tests. -/
def existentialScript (free : z ∉ U) (t : LocalScript q (insert z U) (Full F)) :
    LocalScript (q+1) U (Full (Quantify z F)) := by
  letI := t.finite
  letI := t.comparison
  let T := fun i => forgetLeaf (t.leaves i)
  let f := fun v : t.index → Bool => fun (G : Canvas P) a =>
    t.table v = true ∧ ScanUnchangedBits T (signVector v) G a ∧
      Full (Quantify z ((ScanActiveFamily T (signVector v)).part U)) G a
  let each : ∀ v, LocalScript (q+1) U (f v) := fun v =>
    scriptAnd (scriptConst _) (scriptAnd (inactiveScript t.leaves v)
      (witnessScript free _ (activeScript t.leaves v)))
  apply scriptConvert (scriptSome each)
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

def localizeScript : {q : ℕ} → {U : Finset ℕ} → {F : GTest P} →
    TestScript ColorSource q U F → LocalScript q U (Full F)
  | _,_,_,.eq => by
    refine scriptAtom Subset.rfl (by simp) .eq
      (local_pair ?_ (fun _ _ _ _ _ _ => Iff.rfl))
    intro G a m eq
    exact within_longer (r := 0) ⟨m _ (by simp),eq⟩ (Nat.zero_le _)
  | _,_,_,@TestScript.adj _ _ _ i j => by
    refine scriptAtom Subset.rfl (by simp) .adj
      (local_pair ?_ (fun _ _ _ _ _ _ => Iff.rfl))
    intro G a m e
    exact within_longer (r := 1) (Or.inr ⟨m j (by simp),a i,⟨m i (by simp),rfl⟩,e⟩) (span_pos _)
  | _,_,_,.dist le => scriptDistance _ (by simp) (by simp) le
  | q,_,_,.mark h => scriptMark (initialColumn h q) (mem_singleton_self _)
  | _,_,_,.neg t => scriptNot (localizeScript t)
  | _,_,_,@TestScript.all _ _ _ _ I fi de f t =>
    letI := fi
    letI := de
    scriptAll (f := fun i => Full (f i)) (fun i => localizeScript (t i))
  | _,_,_,.ex h t => existentialScript h (localizeScript t)
  | _,_,_,.enlarge h t => scriptWider (localizeScript t) h

end SparseFO
