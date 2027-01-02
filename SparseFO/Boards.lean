module
public import SparseFO.Streams
public import SparseFO.Replacement

@[expose] public section
open scoped Classical
open Finset Filter
namespace SparseFO

variable {I : Type} {X : I → Type} [DecidableEq I] {i j : I} {k L : ℕ}
  {R : Matrix X} {s : ℕ → X i} {P : Ultrafilter (X i)} {M : Set (X i)}

theorem promoted_rare (big : 2*(L^2+L) < k) (a : Presentation R i k L)
    (d : ∀ f : Fin k → ℕ, Function.Injective f →
      Valid L R i (s ∘ f) ∧ Promote R i (s ∘ f) = Promote R i a.val)
    (t : List I) (nd : t.Nodup) (fresh : i ∉ t) (z : Tests R k L t) :
    Rare L (fun n => Eval R z.p t (Function.update z.x i (s n)) ≠
      Eval (Promote R i a.val) z.p t z.x) := by
  let q := fun j => if j ∈ t then z.p j else fun _ => z.x j
  have good (j) : Valid L R j (q j) := by
    by_cases h : j ∈ t
    · simpa only [q,h,↓reduceIte] using z.valid j h
    simpa only [q,h,↓reduceIte] using constant_valid (k := k) (by omega) R L j (z.x j)
  have change (S : Matrix X) : Eval S z.p t = Eval S q t :=
    funext fun _ => eval_restrict S t (fun j hj => by simp [q,hj]) (fun _ _ => rfl)
  rw [change,change]
  apply rare_from_lists (k := k) (by omega)
  intro f hf
  obtain ⟨v,e⟩ := d f hf
  have w := remaining_valid big good v t nd fresh z.x
  have m := move_first big good v t nd fresh
  rw [e] at m
  rw [← m]
  exact w

/-- Every ordered sublist is a presentation, with one representative inside
the base. The exception bound is for the entire infinite sequence. -/
theorem stream_profiles (d : ProductCopies (fun w x => R (Function.update x i w)) M s P)
    (low : ¬ Ladder (fun w x => R (Function.update x i w)) (L+1)) (big : 2*(L^2+L) < k) :
    Function.Injective s ∧ ∃ a : Presentation R i k L, InBase M a.val ∧
      (∀ f : Fin k → ℕ, Function.Injective f → Function.Injective (s ∘ f) ∧
        Valid L R i (s ∘ f) ∧ Promote R i (s ∘ f) = Promote R i a.val) ∧
      ∀ t : List I, t.Nodup → i ∉ t → ∀ z : Tests R k L t,
        Rare L (fun n => Eval R z.p t (Function.update z.x i (s n)) ≠
          Eval (Promote R i a.val) z.p t z.x) := by
  obtain ⟨v,mv,iv,hv,h⟩ := base_presentation (k := k) d low (by omega)
  let a : Presentation R i k L := ⟨v,iv,hv⟩
  have g (f : Fin k → ℕ) (hf : Function.Injective f) :
      Valid L R i (s ∘ f) ∧ Promote R i (s ∘ f) = Promote R i a.val :=
    ⟨fun y => (h f hf y).2,funext fun y => (h f hf y).1⟩
  exact ⟨stream_distinct d,a,mv,fun f hf => ⟨(stream_distinct d).comp hf,g f hf⟩,
    promoted_rare big a g⟩

theorem rare_eventual {U B N Y : Type} {H : Facts U B N Y} {A : Set Y}
    {C : Copies H A} {p : Y} {T : Y → Prop}
    (r : Rare L (fun i => T (C.pt i) ≠ T p)) : EventualAnswer C p T := by
  obtain ⟨F,_,h⟩ := r
  refine ⟨F.sup id + 1,fun i hi => iff_of_eq ?_⟩
  by_contra bad
  have le : i ≤ F.sup id := le_sup (f := id) (h i bad)
  omega

theorem vote_constant {f : Fin k → Prop} {b : Prop} (pos : 0 < k)
    (h : ∀ i, f i = b) : Vote f = b := by
  rw [show f = fun _ => b from funext h]
  by_cases hb : b
  · have more : k < 2*k := by omega
    simp [Vote,hb,more]
  simp [Vote,hb]

def PairEval (R : Matrix X) (x : (u : I) → X u) (i j : I) (a : X i) (b : X j) :=
  R (Function.update (Function.update x i a) j b)

theorem board_votes (pos : 0 < k) (ne : i ≠ j) (x : (u : I) → X u)
    {t : ℕ → X j} {b : Prop} (h : ∀ a c, PairEval R x i j (s a) (t c) = b)
    (f g : Fin k → ℕ) :
    Promote R i (s ∘ f) (Function.update x j (t 0)) = b ∧
    Promote R j (t ∘ g) (Function.update x i (s 0)) = b ∧
    Promote (Promote R j (t ∘ g)) i (s ∘ f) x = b ∧
    Promote (Promote R i (s ∘ f)) j (t ∘ g) x = b := by
  have swap (a c) : R (Function.update (Function.update x j (t c)) i (s a)) = b := by
    rw [Function.update_comm ne.symm]
    exact h a c
  exact ⟨vote_constant pos (fun u => swap (f u) 0),
    vote_constant pos (fun v => h 0 (g v)),
    vote_constant pos (fun u => vote_constant pos (fun v => h (f u) (g v))),
    vote_constant pos (fun v => vote_constant pos (fun u => swap (f u) (g v)))⟩

/-- The pair marginal on the two sorts is tested on any FO relation over
the base, including the relation obtained by fixing the other coordinates. -/
def JointPairs {A B : Type} (tests : Set (A → B → Prop)) (s : ℕ → A) (t : ℕ → B)
    (P : Ultrafilter A) (Q : Ultrafilter B) :=
  ∀ u v, ∀ F ∈ tests, F (s u) (t v) ↔ Mean P (fun a => Mean Q (F a))

theorem real_joint {V W Y : Type} {Lang : ℕ → Type} {D : StructureOn Lang Y} {A : Set Y}
    {a : ℕ → V → Y} {b : ℕ → W → Y} {p : Ultrafilter (V → Y)} {q : Ultrafilter (W → Y)}
    (prod : ∀ u v, ProductType D A (a u) (b v) p q) :
    JointPairs {F | BinaryOver D A F} a b p q := fun u v F h => prod u v F h

theorem stream_board (pos : 0 < k) (ne : i ≠ j) (x : (u : I) → X u)
    {t : ℕ → X j} {Q : Ultrafilter (X j)} {tests : Set (X i → X j → Prop)}
    (joint : JointPairs tests s t P Q) (over : PairEval R x i j ∈ tests) :
    let b := PairEval R x i j (s 0) (t 0)
    (∀ u v, PairEval R x i j (s u) (t v) = b) ∧ ∀ f g : Fin k → ℕ,
      Promote R i (s ∘ f) (Function.update x j (t 0)) = b ∧
      Promote R j (t ∘ g) (Function.update x i (s 0)) = b ∧
      Promote (Promote R j (t ∘ g)) i (s ∘ f) x = b ∧
      Promote (Promote R i (s ∘ f)) j (t ∘ g) x = b := by
  have eq (u v) := propext ((joint u v _ over).trans (joint 0 0 _ over).symm)
  exact ⟨eq,board_votes pos ne x eq⟩

end SparseFO
