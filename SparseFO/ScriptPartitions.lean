module
public import SparseFO.LocalTables

@[expose] public section
open Function Finset
namespace SparseFO
variable {P I : Type} {q i j d : ℕ} {U V : Finset ℕ} {A B : Answer P} {F : GTest P}

structure LocalBranch (A : Answer P) (test : ℕ → Answer P) (V U : Finset ℕ) (q : ℕ) where
  result : Answer P
  form : LocalScript q U result
  law : ∀ G a, InGround G a U → (∀ i ∈ U, i ∈ V ↔ test i G a) → (result G a ↔ A G a)

def scriptPartition (test : ℕ → Answer P)
    (ready : ∀ i ∈ U, LocalScript q U (test i))
    (branch : ∀ V ⊆ U, LocalBranch A test V U q) : LocalScript q U A := by
  let J := ↥U.powerset
  have sub (v : J) := mem_powerset.mp v.property
  let b := fun v : J => (branch v.val (sub v)).result
  let hb := fun v : J => (branch v.val (sub v)).form
  have correct := fun v : J => (branch v.val (sub v)).law
  let f : J → Answer P := fun v G a => (∀ i : U, test i G a ↔ i.val ∈ v.val) ∧ b v G a
  have ok (v) : LocalScript q U (f v) :=
    scriptAnd (scriptAll (f := fun i : U => fun G a => test i G a ↔ i.val ∈ v.val)
      fun i => scriptSign (ready _ i.property) _) (hb v)
  apply scriptConvert (scriptSome ok)
  intro G a m
  classical
  constructor
  · rintro ⟨v,e,h⟩
    exact (correct v G a m (fun i hi => (e ⟨i,hi⟩).symm)).mp h
  intro hit
  let v : J := ⟨U.filter (fun i => test i G a),mem_powerset.mpr (filter_subset _ _)⟩
  have e (i) (hi : i ∈ U) : i ∈ v.val ↔ test i G a :=
    ⟨fun b => (mem_filter.mp b).2,fun b => mem_filter.mpr ⟨hi,b⟩⟩
  exact ⟨v,fun i => (e i i.property).symm,(correct v G a m e).mpr hit⟩

variable {z : ℕ} {B C : Ink P}
def coveredScript (free : z ∉ V)
    (b : ColumnScript P (q+1) B) (c : ColumnScript P (q+1) C) :
    TestScript (ColumnScript P (q+1)) (q+1) V (CoveredTest q z V B C) := by
  let F : GTest P := fun G S a => B G (a z) ∧ ∀ i : V, ¬ Within G.E S (a i) (Span q) (a z)
  have body : TestScript (ColumnScript P (q+1)) q (insert z V) F := by
    unfold F
    apply jointScript
    · exact .enlarge (singleton_subset_iff.mpr (mem_insert_self _ _)) (.mark b)
    exact .all (fun i : V => .neg (.enlarge (insert_subset (mem_insert_of_mem i.property)
      (singleton_subset_iff.mpr (mem_insert_self _ _))) (.dist le_rfl)))
  let D : GTest P := fun G _ a => ∀ i : V, C G (a i)
  have guard : TestScript (ColumnScript P (q+1)) (q+1) V D :=
    .all (fun i : V => .enlarge (singleton_subset_iff.mpr i.property) (.mark c))
  have eq : CoveredTest q z V B C = fun G S a => D G S a ∧ Quantify z F G S a := by
    have ne (i : V) : i.val ≠ z := fun e => free (e ▸ i.property)
    funext G S a
    simp only [CoveredTest,D,F,Quantify,update_self,update_of_ne (ne _)]
  rw [eq]
  exact jointScript guard (.ex free body)

def localCoverScript (free : z ∉ U) (b : ColumnScript P (q+1) B)
    (c : ColumnScript P (q+1) C) (cover : LocalCover q B C) :
    LocalScript (q+1) U (FarInk q U B) := by
  apply scriptPartition (fun i => Full (OnInk C i)) (fun _ m => scriptMark c m)
  intro V sub
  by_cases n : V.Nonempty
  · refine ⟨_,scriptAtom sub n (coveredScript (fun m => free (sub m)) b c)
      (covered_local z n cover),?_⟩
    intro G a _ eq
    constructor
    · rintro ⟨_,x,m,h,f⟩
      exact ⟨x,m,h,fun i hi near => f ⟨i,(eq i hi).mpr (cover.detect G _ _ h near)⟩ near⟩
    rintro ⟨x,m,h,f⟩
    exact ⟨fun i => (eq _ (sub i.property)).mp i.property,x,m,h,fun i => f _ (sub i.property)⟩
  refine ⟨_,scriptBit b,?_⟩
  intro G a _ eq
  constructor
  · rintro ⟨x,m,h⟩
    exact ⟨x,m,h,fun i hi near => n ⟨i,(eq i hi).mpr (cover.detect G _ _ h near)⟩⟩
  exact fun ⟨x,m,h,_⟩ => ⟨x,m,h⟩

end SparseFO
