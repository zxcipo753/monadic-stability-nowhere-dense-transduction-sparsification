module
public import SparseFO.Splits

@[expose] public section
open Filter Function
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X T I J : Type} {D : StructureOn L X} {N : Set X}

/-- A finite fiber in coordinate c with the other coordinate fixed. -/
def ThinAt (R : (Bool → X) → (J → X) → Prop) (c : Bool) :=
  ∀ y z, ∃ S : Finset X, ∀ v, v (!c) = y → R v z → v c ∈ S

theorem avoid_finite {P : Ultrafilter T} {f : T → X} (diff : ∀ x, ¬ Mean P (fun t => f t = x))
    (S : Finset X) : Mean P (fun t => f t ∉ S) := by
  have a : ∀ᶠ t in (P : Filter T), ∀ i : ↥S, f t ≠ i.val :=
    eventually_all.mpr fun i => (mean_neg _ _).mpr (diff _)
  exact a.mono fun _ h e => h ⟨_,e⟩ rfl

theorem sample_independent [Finite I] {a : I → X} {b : J → X}
    (ind : IndependentOver D N a b) {R : (I → X) → (J → X) → Prop}
    (hr : BinaryOver D N R) (hit : R a b) :
    ∃ a', InBase N a' ∧ R a' b := by
  obtain ⟨p,q,hp,hq,h⟩ := ind
  exact (hp.1.and ((product_inner hp hq hr).mp ((h _ hr).mp hit))).exists

/-- Split the finite parameter tuple along the component of the first
coordinate. Replace the entire other block by points of the base. -/
theorem separate_parameters [Finite J] (law : Splits D N)
    {R : (Bool → X) → (J → X) → Prop} (hr : BinaryOver D N R)
    (v : Bool → X) (z : J → X) (hit : R v z)
    (sep : ApartAt D N (v false) (v true)) :
    ∃ y ∈ N, ∃ w : J → X, (∀ j, w j ∈ N ∨ w j = z j) ∧
      R (fun c => if c then y else v false) w := by
  let s := {j : J | ApartAt D N (v false) (z j)}
  let A := Unit ⊕ ↥s
  let B := Unit ⊕ ↥(sᶜ)
  let a : A → X := Sum.elim (Point (v true)) (fun j => z j.val)
  let b : B → X := Sum.elim (Point (v false)) (fun j => z j.val)
  have sepA (i) : ApartAt D N (a i) (v false) := by
    cases i with
    | inl => exact law.sym sep
    | inr j => exact law.sym j.property
  have ind : IndependentOver D N a b := by
    apply law.join
    rintro i (_|j)
    · exact sepA i
    exact (law.split (sepA i) (z j.val)).resolve_right j.property
  let f (c : Bool) : A ⊕ B := if c then .inl (.inl ()) else .inr (.inl ())
  let g (j : J) : A ⊕ B := if h : j ∈ s then .inl (.inr ⟨j,h⟩) else .inr (.inr ⟨j,h⟩)
  let S := fun (u : A → X) (w : B → X) => R (Sum.elim u w ∘ f) (Sum.elim u w ∘ g)
  have fo : BinaryOver D N S := by
    have eta (u : A ⊕ B → X) : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u :=
      by funext i; cases i <;> rfl
    simpa only [BinaryOver,S,eta] using over_slice hr f g
  have e : Sum.elim a b ∘ f = v := by funext i; cases i <;> rfl
  have t : Sum.elim a b ∘ g = z := by
    funext i
    simp only [comp_apply,g]
    split <;> rfl
  obtain ⟨u,hu,h⟩ := sample_independent ind fo (by unfold S; rwa [e,t])
  have ue : Sum.elim u b ∘ f = fun c : Bool => if c then u (.inl ()) else v false :=
    by funext c; cases c <;> rfl
  unfold S at h
  rw [ue] at h
  refine ⟨_,hu (.inl ()),_,?_,h⟩
  intro j
  simp only [comp_apply,g]
  split
  · exact Or.inl (hu _)
  exact Or.inr rfl

variable [Nonempty X] {P : Ultrafilter (Bool → X)}
  {R : (Bool → X) → (J → X) → Prop} {z : J → X}

theorem trapped_pair [Finite J]
    (law : Splits (PowerModel D P) (DiagonalAt P '' N))
    (hr : BinaryOver D ∅ R) (fin : ThinAt R false)
    (diff : ∀ x, ¬ Mean P (fun v => v false = x)) (hit : Mean P (fun v => R v z)) :
    ¬ ApartAt (PowerModel D P) (DiagonalAt P '' N)
      (LiftBlock P id false) (LiftBlock P id true) := by
  intro sep
  obtain ⟨S,hs,e⟩ := power_compare P (M := N) (R := R) (larger_base hr (Set.empty_subset _))
  obtain ⟨_,⟨y,_,rfl⟩,w,hw,good⟩ := separate_parameters law hs (LiftBlock P id)
    (DiagonalAt P ∘ z) ((e id (fun _ => z)).mpr hit) sep
  have old (j) : ∃ u, DiagonalAt P u = w j := by
    rcases hw j with ⟨u,_,g⟩|g
    · exact ⟨u,g⟩
    exact ⟨z j,g.symm⟩
  choose u hu using old
  let g (v : Bool → X) (c : Bool) := if c then y else v false
  have l : LiftBlock P g = fun c => if c then DiagonalAt P y else LiftBlock P id false :=
    by funext c; cases c <;> rfl
  have t : LiftBlock P (fun _ => u) = w := funext hu
  have ev := (e g (fun _ => u)).mp (by rw [l,t]; exact good)
  obtain ⟨s,h⟩ := fin y u
  obtain ⟨v,out,hv⟩ := (Eventually.and (avoid_finite diff s) ev).exists
  exact out (h (g v) rfl hv)

theorem diagonal_pair {a : I → X} {b : J → X} (h : IndependentOver D N a b)
    (U : Ultrafilter T) :
    IndependentOver (PowerModel D U) (DiagonalAt U '' N) (DiagonalAt U ∘ a) (DiagonalAt U ∘ b) := by
  obtain ⟨p,q,hp,hq,t⟩ := h
  exact power_joint U (fun _ => a) (fun _ => b) hp.1 hq.1
    (fun r hr => (mean_const _ _).trans (t r hr))

theorem free_side [Finite J] {v : Bool → X}
    (law : Splits (PowerModel D P) (DiagonalAt P '' N))
    (hr : BinaryOver D ∅ R) (fin : ThinAt R false)
    (diff : ∀ x, ¬ Mean P (fun u => u false = x)) (hit : Mean P (fun u => R u z))
    (ind : ApartAt D N (v false) (v true)) :
    ∃ c : Bool, ∀ e : Bool, ApartAt (PowerModel D P) (DiagonalAt P '' N)
      (DiagonalAt P (v c)) (LiftBlock P id e) := by
  have no := trapped_pair law hr fin diff hit
  have sep : ApartAt (PowerModel D P) (DiagonalAt P '' N)
      (DiagonalAt P (v false)) (DiagonalAt P (v true)) := diagonal_pair ind P
  rcases law.split sep (LiftBlock P id false) with f|f
  · exact ⟨false,by rintro (_|_); exact f; exact (law.split f _).resolve_right no⟩
  exact ⟨true,by rintro (_|_); exact f; exact (law.split f _).resolve_right no⟩

end SparseFO
