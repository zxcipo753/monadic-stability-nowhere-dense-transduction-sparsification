module
public import SparseFO.AddressTests

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {Ω : Type 1} {X : Ω → Type} {I A : Type} {L T : ℕ → Type} [DecidableEq I]
    [Finite A] {P : SortBook L I A} {D : ∀ o, StructureOn L (X o)}
    {E : ∀ o, StructureOn T (QNode P (D o))}

def TagRule (P : SortBook L I A) (D : ∀ o, StructureOn L (X o))
    (E : ∀ o, StructureOn T (QNode P (D o))) (i : I) (a : SortRule T) :=
  ∀ o (y : QNode P (D o)), y.1 = i → ByRule (E o) (addressMap P D o) a y

def NamesBook (P : SortBook L I A) (D : ∀ o, StructureOn L (X o))
    (E : ∀ o, StructureOn T (QNode P (D o))) :=
  ∀ {V : Type} [Finite V] (p : QExpr P V), FamilyTest E (fun o => p.run (D o))

theorem names_graph (n : NamesBook P D E) {J : Type} [Finite J] (p : QExpr P (J ⊕ Unit)) :
    ∃ g, ∀ o, RuleGraph (E o) g = Feeds p (D o) := by
  obtain ⟨g,t⟩ := n p
  exact ⟨g,fun o => funext fun a => funext fun z => propext (t o (Sum.elim a (Point z)))⟩

theorem names_pair (n : NamesBook P D E) (p : QExpr P TwoRoles) :
    ∃ g : Bare T TwoRoles, ∀ o, AtPair (E o) g = QBinary p (D o) := by
  obtain ⟨g,t⟩ := n p
  refine ⟨g,fun o => funext fun a => funext fun b => propext ?_⟩
  have h := t o (AtTwo a b)
  unfold Interp at h
  rw [show (Empty.elim : Empty → Finset (QNode P (D o))) = fun _ => ∅ from
    funext fun i => i.elim] at h
  exact h

variable [Finite I]

theorem entry_rule (n : NamesBook P D E) {level : I → ℕ} {i : I} (e : SortEntry P level i)
    (ok : ∀ o, Interp (D o) (EntryCheck e) Empty.elim)
    (prev : ∀ j, level j < level i → ∃ a, TagRule P D E j a) :
    ∃ a, TagRule P D E i a := by
  cases e with
  | origin e =>
    refine ⟨.real,?_⟩
    intro o y t
    obtain ⟨z,rfl⟩ := (real_range P y).mp (t.trans e)
    exact ⟨z,address_real P (D o) z⟩
  | pair l r s table hl hr _ =>
    let p := QLift P table
    obtain ⟨a,u⟩ := prev l hl
    obtain ⟨b,v⟩ := prev r hr
    obtain ⟨d,dom⟩ := names_pair n (QPairDomain p)
    obtain ⟨g,graph⟩ := names_graph n p
    refine ⟨.pair a b s d g,?_⟩
    intro o y t
    have h := (pair_tests p i l r s (D o)).mp (ok o).2
    obtain ⟨w,tags,hit⟩ := h.1 y t
    rw [ByRule,dom,graph]
    refine ⟨h.2.2.2,_,_,u o _ (tags (.inl ())),v o _ (tags (.inr ())),?_⟩
    rw [q_pair_domain,show AtTwo (w (.inl ())) (w (.inr ())) = w by
      funext j; rcases j with ⟨⟩|⟨⟩ <;> rfl]
    exact ⟨⟨y,hit⟩,fun z => ⟨fun hz => h.2.1 (Sum.elim w (Point y))
      (Sum.elim w (Point z)) hit hz (fun _ => rfl),fun eq => eq ▸ hit⟩⟩
  | many l k t table hl pos big =>
    let p := QLift P table
    obtain ⟨a,u⟩ := prev l hl
    obtain ⟨g,graph⟩ := names_graph n p
    refine ⟨.many a k t g,?_⟩
    intro o y e
    have h := (list_tests p i l t (D o)).mp (ok o).2
    obtain ⟨w,tags,hit⟩ := h.1 y e
    rw [ByRule,graph]
    exact ⟨pos,big,h.2,w,fun j => u o _ (tags j),hit⟩

end
end SparseFO
