module
public import SparseFO.CopyLadders
public import SparseFO.Uniform

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
variable {X : Type} {d : ℕ}

def AcceptSign : Option Bool → Prop → Prop
  | none,_ => True
  | some true,p => p
  | some false,p => ¬ p

abbrev SignedSample (d : ℕ) := Fin d × (Fin d → Option Bool)

def ConsistentRows (R : X → X → Prop) (S : X → Prop) (b : Fin d → Option Bool)
    (v : Fin d → X) (u : X) :=
  S u ∧ ∀ i, AcceptSign (b i) (R u (v i))

def GuessTrace (R : X → X → Prop) (S : X → Prop) (p : SignedSample d)
    (v : Fin d → X) (x : X) :=
  Tree R p.1.val (fun u => ConsistentRows R S p.2 v u ∧ R u x)

theorem failed_guess {R : X → X → Prop} {S : X → Prop} {y x : X}
    (low : ¬ Tree R (d+1) S) (hy : S y)
    (miss : ¬ (Tree R d (fun u => S u ∧ R u x) ↔ R y x)) :
    ∃ b, (S y ∧ AcceptSign b (R y x)) ∧ ¬ Tree R d (fun u => S u ∧ AcceptSign b (R u x)) := by
  by_cases h : R y x
  · exact ⟨some true,⟨hy,h⟩,fun yes => miss (iff_of_true yes h)⟩
  exact ⟨some false,⟨hy,h⟩,fun no => low ⟨x,Classical.byContradiction
    (fun bad => miss (iff_of_false bad h)),no⟩⟩

theorem consistent_cons (R : X → X → Prop) (S : X → Prop) (b : Fin d → Option Bool)
    (v : Fin d → X) (x : X) (c : Option Bool) :
    ConsistentRows R S (Fin.cons c b) (Fin.cons x v) =
      ConsistentRows R (fun u => S u ∧ AcceptSign c (R u x)) b v := by
  funext u
  apply propext
  simp only [ConsistentRows,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,and_assoc]

theorem signed_sample {R : X → X → Prop} {S : X → Prop} {y : X} {A : Finset X}
    (ne : A.Nonempty) (low : ¬ Tree R d S) (hy : S y) :
    ∃ (p : SignedSample d) (v : Fin d → X), (∀ i, v i ∈ A) ∧
      ∀ x ∈ A, GuessTrace R S p v x ↔ R y x := by
  induction d generalizing S with
  | zero => exact (low ⟨_,hy⟩).elim
  | succ d ih =>
    by_cases yes : ∀ x ∈ A, Tree R d (fun u => S u ∧ R u x) ↔ R y x
    · obtain ⟨a,g⟩ := ne
      refine ⟨⟨Fin.last d,fun _ => none⟩,fun _ => a,fun _ => g,?_⟩
      have e : ConsistentRows R S (fun _ : Fin (d+1) => none) (fun _ => a) = S := by
        funext u; simp [ConsistentRows,AcceptSign]
      intro x hx
      unfold GuessTrace
      rw [e]
      exact yes x hx
    simp only [not_forall,exists_prop] at yes
    obtain ⟨x,hx,miss⟩ := yes
    obtain ⟨b,good,drop⟩ := failed_guess low hy miss
    obtain ⟨⟨i,c⟩,v,h,e⟩ := ih drop good
    refine ⟨⟨i.castSucc,Fin.cons b c⟩,Fin.cons x v,?_,?_⟩
    · intro j
      cases j using Fin.cases <;> simp [hx,h]
    intro z hz
    unfold GuessTrace
    rw [consistent_cons]
    exact e z hz

end SparseFO
