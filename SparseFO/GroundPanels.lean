module
public import SparseFO.TaggedOrder

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable (O : ∀ o, X o → X o → Prop)

def PanelSource {s : InputPanel D} (i : IndexTag s) : WireSource (StoredEdge s) :=
  fun Y G R => ∃ o, (⟨Y,G,R⟩ : Σ Z : Type, (StoredEdge s → Z → Z → Prop) × (Z → Z → Prop)) =
    ⟨NamedPoint s (D o),(TaggedFacts s (D o)).binary,OnNamed i (OnGround (O o))⟩

theorem source_dependent (h : MatrixLow (RealFamily (JointPool O D)) 1 1)
    {s : InputPanel D} (i : IndexTag s) : MonadicallyDependent (WireClass (PanelSource O i)) := by
  apply matrix_outputs (S := NamesToWires i) (Nat.zero_le i.val |>.trans_lt i.isLt) h
  rintro _ _ ⟨_,_,⟨o,e⟩,rfl⟩
  cases e
  exact ⟨_,_,family_mem _ o,_,_,names_to_wires O i o⟩

def GroundReader {s : InputPanel D} (i : IndexTag s)
    (p : ∀ n, L (n+1) → PublicText s (n+1)) :
    CopyScheme (LineLang (WireLang (StoredEdge s))) (LineLang L) (PublicName s ⊕ L 0) 1 where
  domain _ := .mark (.inl (.inl i)) ()
  rel n r _ := match n,r with
    | 0,.inl a => .ex (I := Unit) (.mark (.inr a) (.inl ()))
    | n+1,.inl a => .subst Sum.inl id (WireQuery (p n a))
    | _,.inr (a,b) => .atom (k := 2) (.inr (0,1)) (Fin.cases a (fun _ => b))

variable [∀ k, Countable (L k)] (A : ∀ o, StructureOn L (X o)) (j : ℕ → PoolJob)

def GroundEntry {s : InputPanel (WholePool A j)} (i : IndexTag s)
    (lab : (LabelAt s.1 i).val = GroundTag L) (o : Ω) (x : X o) :
    NamedPoint s (WholePool A j o) :=
  ⟨(i,.inl x),by unfold MemberOf; rw [lab]; exact (ground_tag A j o _).mpr ⟨_,rfl⟩⟩

def GroundReads (s : InputPanel (WholePool A j)) (p : ∀ n, L (n+1) → PublicText s (n+1)) :=
  ∀ n r o (a : Fin (n+1) → X o) (v : Fin (n+1) → NamedPoint s (WholePool A j o)),
    ForgetName ∘ v = Sum.inl ∘ a → (Sat (TaggedFacts s (WholePool A j o)) (p n r) v ↔ A o _ r a)

theorem ground_panel [∀ o, Nonempty (X o)] [Finite (Σ k, L k)]
    (fair : FairPool j) (low : SingletonBounds (RealFamily A)) :
    ∃ (s : InputPanel (WholePool A j)) (i : IndexTag s), (LabelAt s.1 i).val = GroundTag L ∧
      ∃ p, GroundReads A j s p := by
  let F := WholePool A j
  let T := Σ n, L (n+1)
  have : Finite T := Finite.of_injective (fun a : T => (⟨a.1+1,a.2⟩ : Σ n, L n)) (by
    rintro ⟨a,x⟩ ⟨b,y⟩ e
    have t := Nat.succ.inj (congrArg Sigma.fst e : a+1 = b+1)
    cases t; cases e; rfl)
  have t := eventually_all.mpr fun a : T =>
    panel_request (theory_low (whole_stable A j low)) (theory_closed F)
      (pool_formation A j fair) (fun _ => GroundTag L) (GroundRel _ a.2) (Nat.succ_pos _)
      (fun _ => ground_legal A j)
  obtain ⟨s,hs,h⟩ := (t.and (eventually_ge_atTop
    (({⟨_,ground_legal A j⟩},∅,∅) : InputPanel F))).exists
  obtain ⟨i,a⟩ := label_at (h.1 (mem_singleton_self _))
  choose p g using fun n r => (hs ⟨n,r⟩).2
  refine ⟨s,i,congrArg Subtype.val a,p,?_⟩
  intro n r o v z hz
  have e (k) : InsideTag (F o) (GroundTag L) (ForgetName (z k)) :=
    (ground_tag A j o _).mpr ⟨_,congrFun hz k⟩
  exact (g n r _ _ (theory_contains F o) z e).trans (by rw [hz]; exact ground_rel A j o _ r v)

end
end SparseFO
