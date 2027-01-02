module
public import SparseFO.RackPlots

@[expose] public section
open Function Finset
namespace SparseFO

variable {L T : ℕ → Type} {V P : Type} {Ω : Type 1} {X : Ω → Type}

theorem reduct_low {D : ∀ o, StructureOn L (X o)} (E : ∀ o, StructureOn T (X o))
    (low : SingletonBounds (RealFamily D))
    (tests : ∀ n (r : T n), FamilyTest D (fun o v => E o n r v)) :
    SingletonBounds (RealFamily E) := by
  choose f u using tests
  let view : View L T := ⟨.eq () (),f⟩
  have transfer (o : Ω) {P V : Type} (p : RealFO T P V) (M : P → Finset (X o)) (v : V → X o) :
      RealSat (D o) (Relative view p) M v ↔ RealSat (E o) p M v := by
    induction p with
    | eq | mark => rfl
    | atom r a =>
      simp only [Relative,RealSat]
      rw [show M ∘ (Empty.elim : Empty → _) = Empty.elim by funext i; exact i.elim]
      exact u _ r o _
    | neg _ ih => exact not_congr (ih M v)
    | conj _ _ ih jh => exact and_congr (ih M v) (jh M v)
    | allOf _ ih => exact forall_congr' fun i => ih i M v
    | ex _ ih =>
      exact exists_congr fun a => (and_iff_right (fun _ => rfl)).trans (ih M (Sum.elim a v))
    | subst g k _ ih => exact ih (M ∘ g) (v ∘ k)
  intro P _ p
  obtain ⟨n,z⟩ := low P (Relative view p)
  refine ⟨n,?_⟩
  rintro W F ⟨o,e⟩
  cases e
  rintro M ⟨a,b,t⟩
  exact z _ _ (family_mem D o) M ⟨a,b,fun i j => (transfer o p M _).trans (t i j)⟩

variable {I A U B : Type} [DecidableEq I] [Fintype I] [Fintype A]
    (F : Description L I A U B) (K : Structures L)

structure PlotInput where
  carrier : Type
  rich : Nontrivial carrier
  facts : StructureOn L carrier
  mem : K carrier facts
  ok : Interp facts (SortCheck F) Empty.elim

def plotFamily := RealFamily (fun o : PlotInput F K => plotStructure F.book o.facts)

theorem plot_low [∀ n, Countable (L n)] (low : SingletonBounds K) :
    SingletonBounds (plotFamily F K) := by
  let _ : ∀ o : PlotInput F K, Nontrivial o.carrier := PlotInput.rich
  let _ : Encodable (Σ n, ColorLang L Unit n) := Encodable.ofCountable _
  let _ : Encodable (Address I A) := Encodable.ofCountable _
  let D := fun o : PlotInput F K => o.facts
  let x := fun o : PlotInput F K => Classical.arbitrary o.carrier
  have data := book_projection F.book D x
  let H := fullQuotient (pointedBase D x) (addressMap F.book D)
  have names : NamesBook F.book D H := fun p =>
    pull_names data.down (address_pulls F.book D x p)
  obtain ⟨p,pres⟩ := full_presents data
  obtain ⟨rules,cover⟩ := book_rules F names (fun o => o.ok)
  have stable : SingletonBounds (GeneratedSorts (InputColors K Unit) p rules) :=
    marked_bounds (fun W _ E mem u _ => sorts_history p rules (input_colors low) W E mem u)
  have hh : SingletonBounds (RealFamily H) := family_low stable (fun o =>
    ⟨_,_,_,_,⟨D o,_,o.mem,rfl⟩,pres o,cover o⟩)
  apply reduct_low _ hh
  intro n r
  exact names (QRename (QLift F.book (plotTable F.book)) r)

end SparseFO
