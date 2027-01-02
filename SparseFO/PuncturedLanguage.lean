module
public import SparseFO.CopyPullback
public import SparseFO.PrefixLanguage

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L T : ℕ → Type} {K : Structures L} {P X : Type}

theorem one_copy_bounds [Finite P] (T₁ : CopyScheme L T P 1) (low : SingletonBounds K) :
    SingletonBounds (CopyImage T₁ K) := by
  intro Q _ p
  obtain ⟨n,h⟩ := low _ (CopyLift T₁ p (fun _ => 0))
  refine ⟨n,?_⟩
  rintro Y E ⟨X,D,m,M,e,r⟩ N ⟨a,b,g⟩
  apply h X D m (LiftPalette M e N)
  refine ⟨fun i => Prod.snd ∘ e ∘ a i, fun j => Prod.snd ∘ e ∘ b j,?_⟩
  intro i j
  have u := copy_lift_truth r p N (Sum.elim (a i) (b j))
  rw [Subsingleton.elim (Prod.fst ∘ e ∘ Sum.elim (a i) (b j)) (fun _ => 0),
    show Prod.snd ∘ e ∘ Sum.elim (a i) (b j) =
      Sum.elim (Prod.snd ∘ e ∘ a i) (Prod.snd ∘ e ∘ b j) by funext k; cases k <;> rfl] at u
  exact u.trans (g i j)

/-- A substitution may use the removed point any number of times.
The unmodified relations are retained in the first summand. -/
abbrev Punctured (L : ℕ → Type) (n : ℕ) :=
  L n ⊕ (Σ r : Σ k, L k, Fin r.1 → Option (Fin n))

def puncture (D : StructureOn L (Option X)) : StructureOn (Punctured L) X
  | _,.inl r,v => prefixReduct D _ r v
  | _,.inr ⟨r,t⟩,v => D _ r.2 (Option.map v ∘ t)

def punctureScheme (L : ℕ → Type) : CopyScheme L (Punctured L) Unit 1 where
  domain _ := .neg (.mark () ())
  rel
    | _,.inl r,_ => .atom r id
    | _,.inr ⟨r,t⟩,_ => .ex (I := Unit) (.conj (.mark () (.inl ()))
        (.atom r.2 (fun i => (t i).elim (.inl ()) Sum.inr)))

theorem puncture_read (D : StructureOn L (Option X)) :
    ReadsCopy (punctureScheme L) D (fun _ => {none}) (fun x => (0,some x)) (puncture D) := by
  refine ⟨fun _ _ e => Option.some.inj (congrArg Prod.snd e),?_,?_⟩
  · intro i x
    rw [Subsingleton.elim i 0]
    cases x <;> simp [punctureScheme,RealSat,Point]
  rintro n (r|⟨r,t⟩) v
  · exact Iff.rfl
  have eq (a : Unit → Option X) (h : a () = none) :
      Sum.elim a (some ∘ v) ∘ (fun i => (t i).elim (.inl ()) Sum.inr) =
        Option.map v ∘ t := by
    funext i; simp only [comp_apply]; cases t i
    · exact h
    rfl
  change (∃ a : Unit → Option X, a () ∈ ({none} : Finset _) ∧
    D _ r.2 (Sum.elim a (some ∘ v) ∘ (fun i => (t i).elim (.inl ()) Sum.inr))) ↔ _
  simp only [mem_singleton]
  exact ⟨fun ⟨a,h,b⟩ => by rw [eq a h] at b; exact b, fun b => ⟨fun _ => none,rfl,by rw [eq _ rfl]; exact b⟩⟩

def cutSlots {n : ℕ} (J : Finset (Fin n)) (i : Fin n) :
    Option (Fin (Fintype.card (OldPosition J))) :=
  if h : i ∈ J then none else some (cutIndex J ⟨i,h⟩)

theorem puncture_slice {n : ℕ} (D : StructureOn L (Option X)) (r : L n)
    (J : Finset (Fin n)) (w : OldPosition J → X) :
    puncture D _ (.inr ⟨⟨n,r⟩,cutSlots J⟩) (w ∘ (cutIndex J).symm) ↔
      D n r (spliceTuple J w) := by
  rw [puncture]
  refine iff_of_eq (congrArg (D n r) ?_)
  funext i
  by_cases h : i ∈ J <;> simp [spliceTuple,cutSlots,h]

end
end SparseFO
