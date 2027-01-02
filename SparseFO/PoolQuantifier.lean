module
public import SparseFO.PoolAtoms

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X R S J I V P Q : Type} {L : ℕ → Type}
    {p : RealFO (PoolLang L) P V} {f : V → I ⊕ J}

variable {H : Type} [Finite H]

def MixSlots (f : V → I ⊕ J) (s : H → Prop) : H ⊕ V → (H ⊕ I) ⊕ (H ⊕ J) :=
  Sum.elim (fun i => if s i then .inl (.inl i) else .inr (.inl i)) (Sum.map Sum.inr Sum.inr ∘ f)

omit [Finite H] in
theorem pool_mix [Nonempty X] [Infinite R] (f : V → I ⊕ J)
    (a : I → X) (u : J → R) (p : (H ⊕ V → X ⊕ R) → Prop) :
    (∃ z, p (Sum.elim z (Blended f a u))) ↔
    ∃ (s : H → Prop), ∃ x r, p (Blended (MixSlots f s) (Sum.elim x a) (Sum.elim r u)) := by
  have back (s : H → Prop) (x : H → X) (r : H → R) :
      Blended (MixSlots f s) (Sum.elim x a) (Sum.elim r u) =
      Sum.elim (fun i => if s i then Sum.inl (x i) else Sum.inr (r i)) (Blended f a u) := by
    funext i
    rcases i with i|i
    · by_cases e : s i <;> simp [Blended,MixSlots,e]
    cases e : f i <;> simp [Blended,MixSlots,e]
  simp only [back]
  constructor
  · rintro ⟨z,h⟩
    have each (i) : ∃ (d : Prop) (x : X) (r : R), (if d then Sum.inl x else Sum.inr r) = z i := by
      cases z i with
      | inl x => exact ⟨True,x,Classical.ofNonempty,by simp⟩
      | inr r => exact ⟨False,Classical.ofNonempty,r,by simp⟩
    choose s x r e using each
    exact ⟨s,x,r,by rwa [funext e]⟩
  exact fun ⟨_,_,_,g⟩ => ⟨_,g⟩

def TailPoss {A : (H → Prop) → Type} (b : ∀ s, TailPick P (H ⊕ J) (A s)) :
    TailPick P J (Set (Σ s, A s)) :=
  fun R _ c m u => {i | ∃ r, b i.1 R c m (Sum.elim r u) = i.2}

theorem tail_poss [Finite J] {A : (H → Prop) → Type} (b : ∀ s, TailPick P (H ⊕ J) (A s))
    (e : ∀ s, ConsistentPick (b s)) : ConsistentPick (TailPoss b) := by
  intro R S _ _ c d u v t
  ext i
  constructor
  · rintro ⟨r,g⟩
    obtain ⟨z,l⟩ := tail_back c d t r
    exact ⟨z,(e i.1 _ _ _ _ _ _ l).symm.trans g⟩
  rintro ⟨r,g⟩
  obtain ⟨z,l⟩ := tail_back d c (u := v) (v := u)
    ⟨fun j => (t.1 j).symm,fun j k => (t.2 j k).symm⟩ r
  exact ⟨z,(e i.1 _ _ _ _ _ _ l).symm.trans g⟩

theorem split_ex [Finite J] (f : V → I ⊕ J) (q : RealFO (PoolLang L) P (H ⊕ V))
    (h : ∀ s : H → Prop, SplitPool q (MixSlots f s)) : SplitPool (.ex q) f := by
  unfold SplitPool at h
  choose A fin g b e t using h
  let _ : ∀ s, Finite (A s) := fin
  let B := Σ s, A s
  let z (w : Set B) : RealFO L P I :=
    .neg (.allOf fun i : ↥w => .neg (.ex (I := H) (g i.val.1 i.val.2)))
  refine ⟨Set B,inferInstance,z,TailPoss b,tail_poss b e,?_⟩
  intro X R _ _ D c M a u
  let w := TailPoss b R c (RightPaint M) u
  change (∃ z, RealSat (PoolBase D c) q M (Sum.elim z (Blended f a u))) ↔ _
  rw [pool_mix f a u (RealSat (PoolBase D c) q M)]
  change _ ↔ ¬ ∀ i : ↥w, ¬ ∃ x,
    RealSat D (g i.val.1 i.val.2) (LeftPaint M) (Sum.elim x a)
  constructor
  · rintro ⟨s,x,r,hx⟩ no
    exact no ⟨⟨s,_⟩,r,rfl⟩ ⟨x,(t s _ _ _ _ M _ _).mp hx⟩
  intro bad
  obtain ⟨⟨⟨s,y⟩,r,hr⟩,p⟩ := not_forall.mp bad
  obtain ⟨x,hx⟩ := not_not.mp p
  refine ⟨s,x,r,(t s _ _ _ _ M _ _).mpr ?_⟩
  change b s R c (RightPaint M) (Sum.elim r u) = y at hr
  rw [hr]
  exact hx

theorem split_pool [Finite J] (p : RealFO (PoolLang L) P V) (f : V → I ⊕ J) :
    SplitPool p f := by
  induction p generalizing I J with
  | eq i j => exact pool_equality f i j
  | mark i j => exact pool_mark f i j
  | atom r v => exact pool_atom f r v
  | neg _ ih =>
    obtain ⟨A,a,q,b,e,t⟩ := ih f
    exact ⟨A,a,fun i => .neg (q i),b,e,fun _ _ _ _ _ _ _ _ _ => not_congr (t _ _ _ _ _ _ _)⟩
  | conj _ _ ih jh =>
    obtain ⟨A,a,q,b,e,t⟩ := ih f
    obtain ⟨B,z,r,d,g,h⟩ := jh f
    exact ⟨A × B,inferInstance,fun i => .conj (q i.1) (r i.2),
      (fun R _ c m u => (b R c m u,d R c m u)),fun _ _ _ _ _ _ _ _ l =>
        Prod.ext (e _ _ _ _ _ _ l) (g _ _ _ _ _ _ l),
      fun _ _ _ _ _ _ _ _ _ => and_congr (t _ _ _ _ _ _ _) (h _ _ _ _ _ _ _)⟩
  | @allOf _ _ H _ g ih =>
    have m := fun i => ih i f
    unfold SplitPool at m
    choose A a q b e t using m
    let _ : ∀ i, Finite (A i) := a
    exact ⟨∀ i, A i,inferInstance,fun v => .allOf fun i => q i (v i),
      (fun R _ c m u i => b i R c m u),fun _ _ _ _ _ _ _ _ l => funext fun i => e i _ _ _ _ _ _ l,
      fun _ _ _ _ _ _ _ _ _ => forall_congr' fun i => t i _ _ _ _ _ _ _⟩
  | ex p ih => exact split_ex f p fun s => ih (MixSlots f s)
  | subst g v p ih =>
    obtain ⟨A,a,q,b,e,t⟩ := ih (f ∘ v)
    exact ⟨A,a,fun i => .subst g id (q i),fun R _ c m u => b R c (m ∘ g) u,
      fun _ _ _ _ _ _ _ _ l => e _ _ _ _ _ _ l,fun X R _ _ D c M x u =>
        t X R D c (M ∘ g) x u⟩

end
end SparseFO
