module
public import SparseFO.RackNumericalFrame

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} [ShelfKeys L] {w : ℕ} (a : Fits L w) (h : WiredBounds L)
    {X : Type} {D : StructureOn L X}

def deckCutTest (i : ℕ) : Wiring (CounterexampleTo (UniversalSchedule a) i) :=
  .neg (wireOK (wireSchedule a i).data)

theorem cut_refuted : Refutable (CounterexampleTo (UniversalSchedule a)) (NumericalTheory h) := by
  obtain ⟨g,sub⟩ := stable_envelope (numerical_stability h)
  obtain ⟨j,ok⟩ := scheduled_description a g
  exact ⟨j,fun _ _ m t => t (ok _ _ (sub _ _ m.1 m))⟩

def cutNumber := refutedNumber (numericalFrame h) (deckCutTest a) (cut_refuted a h)

theorem cut_number (mem : NumericalTheory h X D) :
    PassesAt (UniversalSchedule a) D (cutNumber a h) :=
  not_not.mp ((refuted_number (numericalFrame h) (deckCutTest a) (cut_refuted a h)).2 X D mem)

theorem selected_number {j : ℕ} (mem : Nonempty X → NumericalTheory h X D)
    (sel : Selected (UniversalSchedule a) D j) : j ≤ cutNumber a h+1 := by
  rcases sel with ⟨_,rfl⟩|⟨ne,i,f,rfl⟩
  · exact Nat.zero_le _
  exact Nat.succ_le_succ (f.2 _ (cut_number a h (mem ne)))

variable (G : SchemeData L) [u : SchemeWiring G] (r : ℕ)

def minorTest (i : ℕ) : Wiring (MinorGoals G.desc r i) :=
  .conj (wireOK u.data) (wireMinor u.data r (i+2))

theorem minor_refuted : Refutable (MinorGoals G.desc r) (NumericalTheory h) := by
  obtain ⟨g,sub⟩ := stable_envelope (numerical_stability h)
  obtain ⟨n,t,b⟩ := exclusion_sentence G.desc g r
  refine ⟨n-2,?_⟩
  unfold MinorGoals
  rw [Nat.sub_add_cancel t]
  exact fun _ _ m => b _ _ (sub _ _ m.1 m)

def minorNumber := refutedNumber (numericalFrame h) (minorTest G r) (minor_refuted h G r)

theorem minor_number (mem : NumericalTheory h X D) (t : Interp D (LocalOK G.desc) Empty.elim) :
    ¬ CliqueMinor ((BuiltHost G.desc D).binary ()) r (minorNumber h G r+2) := by
  have := mem.1
  exact fun b => (refuted_number (numericalFrame h) (minorTest G r)
    (minor_refuted h G r)).2 X D mem ⟨t,(host_minor_test G.desc D r _).mpr b⟩

def banNumber :=
  (range (cutNumber a h+1)).sup (fun i => minorNumber h (UniversalSchedule a i) r) + 2

theorem ban_number {m j : ℕ} {D : StructureOn L (Fin m)}
    (mem : Nonempty (Fin m) → NumericalTheory h _ D)
    {H : RackFor (UniversalSchedule a) m j} (rep : Stamped (UniversalSchedule a) D j H) :
    ¬ CliqueMinor (H.graph.binary ()) r (banNumber a h r) := by
  obtain ⟨e,_,_,_,adj⟩ := rep.2
  intro bad
  have minor := minor_push e.injective (fun x y t => (adj x y).mp t) bad
  rcases rep.1 with ⟨empty,rfl⟩|⟨ne,i,first,rfl⟩
  · let T := (WithEmpty (UniversalSchedule a) 0).desc
    have : IsEmpty (QNode T.book D) :=
      ⟨fun x => empty.false ((code_onto T.book x).choose T.book.first)⟩
    exact (empty_host (LocalFacts T D) r).2
      (minor_order (by unfold banNumber; omega) minor)
  have le := first.2 _ (cut_number a h (mem ne))
  exact minor_number h (UniversalSchedule a i) r (mem ne) first.1
    (minor_order (Nat.add_le_add_right (le_sup
      (f := fun j => minorNumber h (UniversalSchedule a j) r)
      (mem_range.mpr (Nat.lt_succ_of_le le))) 2) minor)

end SparseFO
