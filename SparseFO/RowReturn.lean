module
public import SparseFO.RowImages
import all SparseFO.Role

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {K : Structures L} {A : Bare L Unit → Prop} {X I J : Type}
  {D : StructureOn L X} {R T : Signal L I}
variable [Fintype I] [DecidableEq I] {k l : ℕ} {u q : I → Bare L Unit} {r : Bare L I}
  {g : I → Bare L (Fin k ⊕ Unit)} {d : I → ℕ}

omit [Fintype I] [DecidableEq I] in
theorem read_roles [Finite I] (u : I → Bare L Unit) :
    Readable K A (fun _ D => InRoles D u) :=
  read_all (F := fun i _ D v => InsideTag D (u i) (v i)) (fun i => read_one (u i) i)

theorem rows_return {b : I → Bare L TwoRoles} (tags : ∀ i, A (q i))
    (a : ∀ X D, K X D → RowNames D u q r b)
    (guard : ∀ X D, K X D → GuardedOn D u r)
    (sub : Readable K A (Field (RowCall r b))) : Readable K A (Field r) := by
  have links (i) : SmallLink K (b i) := link_of_function fun X D m _ _ _ h t =>
    (((a X D m i).2.2.2 _ _ _ _ h t).mpr rfl)
  have joint : Readable K A (fun _ D (v : I ⊕ I → _) =>
      LinkedRows D b (v ∘ Sum.inr) (v ∘ Sum.inl) ∧ Interp D (RowCall r b) (v ∘ Sum.inl)) :=
    read_and (read_all (F := fun i X D (v : I ⊕ I → X) => Interp D (b i) (AtTwo (v (.inr i)) (v (.inl i))))
      (fun i => read_link (I := I ⊕ I) (links i) (.inr i) (.inl i))) (read_pre sub Sum.inl)
  apply read_congr (read_bounded joint tags (fun X D m _ _ h i => ((a X D m i).1 _ _ (h.1 i)).2))
  intro X D m v
  constructor
  · rintro ⟨w,h,t⟩
    exact (row_call_truth (a X D m) h).mp t
  intro t
  choose w h using fun i => (a X D m i).2.1 _ (guard X D m v t i)
  exact ⟨w,h,(row_call_truth (a X D m) h).mpr t⟩

abbrev Remaining (i : I) := ↥(univ.erase i)

def ShortCall (r : Bare L I) (i : I) : Bare L (Remaining i) :=
  .ex (I := I) (.conj (.subst id Sum.inl r)
    (.allOf fun j => .eq (.inl j.val) (.inr j)))

theorem short_call (D : StructureOn L X) (r : Bare L I) (i : I) (v : Remaining i → X) :
    Interp D (ShortCall r i) v ↔ ∃ w, Interp D r w ∧ ∀ j : Remaining i, w j = v j := Iff.rfl

theorem zero_row (low : TypedRank D u r d) {i : I} (z : d i = 0)
    (typed : GuardedOn D u r) (x : I → X) :
    Interp D r x ↔ InRoles D u x ∧ Interp D (ShortCall r i) (x ∘ Subtype.val) := by
  rw [short_call]
  refine ⟨fun t => ⟨typed _ t,x,t,fun _ => rfl⟩,?_⟩
  rintro ⟨hx,w,hw,e⟩
  have eq : update x i (w i) = w := by
    funext j
    by_cases g : j = i
    · subst j; simp
    rw [update_of_ne g]
    exact (e ⟨j,mem_erase.mpr ⟨g,mem_univ _⟩⟩).symm
  by_contra bad
  have no := low i
  rw [z] at no
  exact no ⟨x,⟨w i,typed _ hw i,by simpa only [eq] using hw⟩,x i,hx i,by simpa using bad⟩

/-- The arity hypothesis does not prescribe a rank budget for a new relation. -/
def Shorter (K : Structures L) (A : Bare L Unit → Prop) (n : ℕ) :=
  ∀ (J : Type) [Fintype J], Nonempty J → Fintype.card J < n →
    ∀ (v : J → Bare L Unit) (p : Bare L J), (∀ j, A (v j)) →
      (∀ X D, K X D → GuardedOn D v p) → Readable K A (Field p)

theorem omit_position [Nontrivial I] (prev : Shorter K A (Fintype.card I))
    (tags : ∀ i, A (u i)) (typed : ∀ X D, K X D → GuardedOn D u r)
    (low : ∀ X D, K X D → TypedRank D u r d)
    {i : I} (z : d i = 0) : Readable K A (Field r) := by
  have size : Fintype.card (Remaining i) + 1 = Fintype.card I := by
    unfold Remaining
    rw [Fintype.card_coe,card_erase_add_one (mem_univ i),card_univ]
  have two : 1 < Fintype.card I := Fintype.one_lt_card
  have sub := prev (Remaining i) (Fintype.card_pos_iff.mp (by omega)) (by omega)
    (u ∘ Subtype.val) (ShortCall r i) (fun j => tags _) (by
      intro X D m y hit j
      obtain ⟨x,h,e⟩ := (short_call _ _ _ _).mp hit
      rw [← e]
      exact typed X D m x h j)
  exact read_congr (read_and (read_roles u) (read_pre sub Subtype.val))
    (fun X D m x => (zero_row (low X D m) z (typed X D m) x).symm)

omit [Fintype I] [DecidableEq I] in
theorem single_position [Nonempty I] [Subsingleton I] (r : Bare L I) :
    Readable K A (Field r) := by
  let i := Classical.ofNonempty (α := I)
  apply read_congr (read_one (.subst id (fun _ => ()) r) i)
  intro X D _ x
  have eq : Point (x i) ∘ (fun _ : I => ()) = x := funext fun j => congrArg x (Subsingleton.elim i j)
  simp only [Field,InsideTag,Interp,RealSat,comp_id,eq]

end
end SparseFO
