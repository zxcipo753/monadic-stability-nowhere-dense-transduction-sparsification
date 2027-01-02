module
public import SparseFO.CompilerTargets

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} [Fintype (PositiveSymbols L)]
    {X : Type} {S : ℕ → SchemeData L} {D : StructureOn L X} {i j : ℕ}

def Selected (S : ℕ → SchemeData L) (D : StructureOn L X) (i : ℕ) :=
  (IsEmpty X ∧ i = 0) ∨ (Nonempty X ∧ ∃ k, FirstPass S D k ∧ i = k+1)

theorem selected_unique (u : Selected S D i) (v : Selected S D j) : i = j := by
  rcases u with ⟨a,rfl⟩|⟨a,m,h,rfl⟩ <;> rcases v with ⟨b,rfl⟩|⟨b,n,t,rfl⟩
  · rfl
  · exact (a.false b.some).elim
  · exact (b.false a.some).elim
  exact congrArg Nat.succ (first_pass_unique h t)

def ScheduledHosts (S : ℕ → SchemeData L) (K : Structures L) (Y : Type) (G : Y → Y → Prop) :=
  ∃ (X : Type) (_ : Finite X) (D : StructureOn L X) (i : ℕ), K X D ∧ Selected S D i ∧
    (⟨Y,G⟩ : Σ W : Type, W → W → Prop) =
    ⟨SchemeVertex (WithEmpty S i) D,(BuiltHost (WithEmpty S i).desc D).binary ()⟩

theorem direct_simple {Y : Type} {G : Y → Y → Prop} (h : ScheduledHosts S K Y G) :
    Finite Y ∧ Simple G := by
  obtain ⟨_,_,_,_,_,_,e⟩ := h
  cases e
  exact ⟨finite_host _ _,graph_simple _⟩

def DecodedAt (S : ℕ → SchemeData L) (k : ℕ) (D : StructureOn L X) (i : Fin (k+2)) :=
  Selected S D i ∧
  CorrectGraph (IndexedHost (WithEmpty S) D i) (SharedReader (WithEmpty S) (k+1))
    D (LocalPoint (WithEmpty S i).desc D)

variable {h : LadderBook L} {k : ℕ} (u : ∀ X D, Gamma h X D → PassesAt S D k)
    (m : ∀ X D, K X D → Nonempty X → Gamma h X D)
include u m

theorem direct_uniform [Finite X] (e : K X D) :
    ∃ i : Fin (k+2), DecodedAt S k D i ∧
      ScheduledHosts S K _ ((IndexedHost (WithEmpty S) D i).binary ()) := by
  have mem : IsEmpty X ∨ Gamma h X D := by
    rcases isEmpty_or_nonempty X with a|a
    · exact .inl a
    exact .inr (m _ _ e a)
  obtain ⟨_,g⟩ := total_reader S h u 0
  obtain ⟨i,t,_,_,r,_⟩ := g _ D mem
  rcases isEmpty_or_nonempty X with a|a
  · let z : Fin (k+2) := 0
    have sel : Selected S D z := .inl ⟨a,rfl⟩
    refine ⟨z,⟨sel,?_⟩,X,inferInstance,D,z,e,sel,rfl⟩
    exact guarded_reader (S := fun j : Fin (k+2) => SchemeColors (WithEmpty S j)) _ z
      (List.mem_finRange z) (BuiltHost (WithEmpty S z).desc D) Vertex.marker
      (fun j => LocalReader (WithEmpty S j).desc) (empty_read _ D)
  rcases t with ⟨b,_⟩|w
  · exact (b.false a.some).elim
  have sel : Selected S D i := .inr ⟨a,w⟩
  exact ⟨i,⟨sel,r⟩,X,inferInstance,D,i,e,sel,rfl⟩

theorem direct_sparse : NowhereDense (ScheduledHosts S K) := by
  intro r
  obtain ⟨n,ban⟩ := total_reader S h u r
  refine ⟨max 2 n,?_⟩
  rintro _ _ ⟨Y,_,F,j,e,sel,t⟩
  cases t
  have mem : IsEmpty Y ∨ Gamma h Y F := by
    rcases isEmpty_or_nonempty Y with a|a
    · exact .inl a
    exact .inr (m _ _ e a)
  obtain ⟨i,b,_,_,_,no⟩ := ban _ F mem
  rcases sel with ⟨empty,rfl⟩|⟨ne,l,w,rfl⟩
  · let T := (WithEmpty S 0).desc
    have : IsEmpty (QNode T.book F) :=
      ⟨fun x => empty.false ((code_onto T.book x).choose T.book.first)⟩
    exact fun bad => (empty_host (LocalFacts T F) r).2 (minor_order (le_max_left _ _) bad)
  rcases b with ⟨a,_⟩|⟨t,q,z⟩
  · exact (a.false ne.some).elim
  rw [first_pass_unique q w] at z
  rw [← z]
  exact fun bad => no (minor_order (le_max_right _ _) bad)

end
end SparseFO
