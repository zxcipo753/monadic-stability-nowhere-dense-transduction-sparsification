module
public import SparseFO.RulePartition
public import SparseFO.MarkedSorts

@[expose] public section
open Function Set
open scoped Classical
namespace SparseFO
variable {L T : ℕ → Type} {X I J K C V : Type} {D : StructureOn L X}
  {M A B : Set X}

def SeparatesRows (A B : Set X) (R : (I → X) → (J → X) → Prop)
    (c : (I → X) → C) :=
  ∀ x x' y, InBase A x → InBase A x' → InBase B y → c x = c x' → (R x y ↔ R x' y)

theorem old_compare [Finite I] [Finite J] (fs : SetFS D M B A)
    (R : (I → X) → (J → X) → Prop) (h : BinaryOver D M R)
    {x x' : I → X} {y : J → X} (a : InBase A x) (b : InBase A x') (c : InBase B y)
    (eq : ∀ S, Over D M S → (S x ↔ S x')) (p : R x y) : R x' y := by
  by_contra bad
  have t : InBase A (Sum.elim x x') := by rintro (i|i); exact a i; exact b i
  let F := fun v (u : I ⊕ I → X) => R (u ∘ Sum.inl) v ∧ ¬ R (u ∘ Sum.inr) v
  have test : BinaryOver D M F :=
    over_and (over_pre (binary_flip h) (Sum.map id Sum.inl))
      (over_not (over_pre (binary_flip h) (Sum.map id Sum.inr)))
  obtain ⟨u,hu,k,l⟩ := fs _ _ _ _ c t F test ⟨p,bad⟩
  have g : Over D M (fun v => R v u) := over_fix (binary_flip h) id hu
  exact l ((eq _ g).mp k)

theorem record_old [∀ n, Countable (L n)] [Nonempty X] [Finite I] [Finite J]
    (small : M.Countable) (fs : SetFS D M B A)
    {R : (I → X) → (J → X) → Prop} (h : BinaryOver D M R) :
    ∃ c : (I → X) → Set ℕ, SeparatesRows A B R c := by
  let S := {p : (I → X) → Prop | Over D M p}
  let _ : Countable ↥S := countable_over D M small
  obtain ⟨e,inj⟩ := Countable.exists_injective_nat ↥S
  let c := fun x => {n | ∃ p : ↥S, e p = n ∧ p.val x}
  have hit (x) (p : ↥S) : e p ∈ c x ↔ p.val x :=
    ⟨fun ⟨q,g,t⟩ => inj g ▸ t,fun t => ⟨_,rfl,t⟩⟩
  refine ⟨c,fun x x' y a b d eq => ?_⟩
  have same (p) (t : Over D M p) : p x ↔ p x' := by
    rw [← show e ⟨p,t⟩ ∈ c x ↔ p x from hit _ _,eq]
    exact hit _ _
  exact ⟨old_compare fs _ h a b d same,old_compare fs _ h b a d fun p t => (same p t).symm⟩

noncomputable def ExtendMask (g : V → I ⊕ J) (s : Set K) : K ⊕ V → (K ⊕ I) ⊕ (K ⊕ J) :=
  Sum.elim (fun i => if i ∈ s then .inl (.inl i) else .inr (.inl i))
    (Sum.map Sum.inr Sum.inr ∘ g)

noncomputable def WithMask (s : Set K) (a b : K → X) (i : K) := if i ∈ s then a i else b i

theorem mask_eval (g : V → I ⊕ J) (s : Set K) (x : I → X) (y : J → X) (a b : K → X) :
    Sum.elim (Sum.elim a x) (Sum.elim b y) ∘ ExtendMask g s =
    Sum.elim (WithMask s a b) (Sum.elim x y ∘ g) := by
  funext i
  rcases i with i|i
  · by_cases h : i ∈ s <;> simp [WithMask,ExtendMask,h]
  simp only [ExtendMask,comp_apply,Sum.elim_inr]
  cases g i <;> rfl

theorem quantified_record (cover : B ∪ A = univ) (base : ∃ z, z ∈ A ∧ z ∈ B)
    (g : V → I ⊕ J) (F : (K ⊕ V → X) → Prop)
    (h : ∀ s : Set K, ∃ c : (K ⊕ I → X) → C,
      SeparatesRows A B (fun x y => F (Sum.elim x y ∘ ExtendMask g s)) c) :
    ∃ c : (I → X) → (Set K → Set C), SeparatesRows A B
      (fun x y => ∃ v, F (Sum.elim v (Sum.elim x y ∘ g))) c := by
  choose c hc using h
  obtain ⟨z,az,bz⟩ := base
  let f := fun x s => {t | ∃ a, InBase A a ∧ c s (Sum.elim a x) = t}
  have step (x x' y) (u : InBase A x) (u' : InBase A x') (v : InBase B y) (eq : f x = f x')
      (w : K → X) (p : F (Sum.elim w (Sum.elim x y ∘ g))) :
      ∃ w', F (Sum.elim w' (Sum.elim x' y ∘ g)) := by
    let s := {i | w i ∈ A}
    let a := WithMask s w (fun _ => z)
    let b := WithMask s (fun _ => z) w
    have ha : InBase A a := by
      intro i
      by_cases e : i ∈ s
      · simpa only [a,WithMask,ite_eq_left e] using (show w i ∈ A from e)
      simpa only [a,WithMask,ite_eq_right e] using az
    have hb : InBase B b := by
      intro i
      by_cases e : i ∈ s
      · simpa only [b,WithMask,ite_eq_left e] using bz
      have m : w i ∈ B ∪ A := cover.symm ▸ mem_univ _
      simpa only [b,WithMask,ite_eq_right e] using m.resolve_right e
    have key : WithMask s a b = w := by
      funext i; by_cases e : i ∈ s <;> simp [WithMask,a,b,e]
    have mem : c s (Sum.elim a x) ∈ f x s := ⟨a,ha,rfl⟩
    rw [eq] at mem
    obtain ⟨a',ha',e⟩ := mem
    have t := hc s (Sum.elim a x) (Sum.elim a' x') (Sum.elim b y)
      (by rintro (i|i); exact ha i; exact u i) (by rintro (i|i); exact ha' i; exact u' i)
      (by rintro (i|i); exact hb i; exact v i) e.symm
    dsimp only at t
    rw [mask_eval,mask_eval,key] at t
    exact ⟨_,t.mp p⟩
  exact ⟨f,fun x x' y u u' v e =>
    ⟨fun ⟨w,p⟩ => step x x' y u u' v e w p,
      fun ⟨w,p⟩ => step x' x y u' u v e.symm w p⟩⟩

end SparseFO
