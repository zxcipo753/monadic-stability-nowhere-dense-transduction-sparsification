module
public import SparseFO.TableChecks

@[expose] public section
open Function
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {I A J V X : Type} [DecidableEq I] [Finite A]
    {P : SortBook L I A} {D : StructureOn L X} {M : Set X}

abbrev QAtlas (P : SortBook L I A) (D : StructureOn L X) (M : Set X) :=
  Atlas D M (QFiber P D)

def BookLinked (P : SortBook L I A) (D : StructureOn L X) (M : Set X) (C : QAtlas P D M) :=
  ∀ x : QNode P D, BinaryOver D M fun a b =>
    PresentsNode P D x.1 a ⟨x.1,(C x).read b⟩

theorem book_charts (P : SortBook L I A) (el : ElementaryBase D M) :
    ∃ C, BookLinked P D M C ∧ ∀ i (x y : QFiber P D i), C ⟨i,x⟩ = C ⟨i,y⟩ := by
  have each (i : I) (ne : Nonempty (QFiber P D i)) :
      ∃ c : Chart D M (QFiber P D i), BinaryOver D M fun a b =>
        PresentsNode P D i a ⟨i,c.read b⟩ := by
    obtain ⟨x⟩ := ne
    let dom := LiveCode P D i
    let q := fun a => if h : dom a then (QMk P D i a h).2 else x
    have eq (a) (h : dom a) : q a = (QMk P D i a h).2 := by simp [q,h]; rfl
    have onto (y) : ∃ a, dom a ∧ q a = y := by
      rcases y with ⟨_,a,h,rfl⟩
      exact ⟨a,h,eq a h⟩
    have hd : Over D M dom := bare_over D (QDom P i) M
    have ker : BinaryOver D M fun a b => dom a ∧ dom b ∧ q a = q b := by
      apply over_congr (over_and (over_pre hd Sum.inl) (over_and (over_pre hd Sum.inr)
        (bare_over D (QSame P i Sum.inl Sum.inr) M)))
      intro v
      rw [q_same]
      refine and_congr_right fun l => and_congr_right fun r => ?_
      rw [eq _ l,eq _ r]
      exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
    obtain ⟨c,e,yes,_⟩ := total_chart el dom hd q onto ker x
    refine ⟨c,?_⟩
    apply over_congr (over_and (over_pre hd Sum.inl) (over_pre c.kernel (Sum.map (cast e) id)))
    intro v
    have step (h : dom (v ∘ Sum.inl)) :
        c.read ((v ∘ Sum.inl) ∘ cast e) = (QMk P D i (v ∘ Sum.inl) h).2 :=
      (yes _ h).trans (eq _ h)
    constructor
    · rintro ⟨h,k⟩
      exact ⟨h,congrArg (Sigma.mk i) ((step h).symm.trans k)⟩
    rintro ⟨h,k⟩
    exact ⟨h,(step h).trans (eq_of_heq (Sigma.mk.inj k).2)⟩
  choose c hc using each
  exact ⟨fun z => c z.1 ⟨z.2⟩,fun _ => hc _ _,fun _ _ _ => rfl⟩

theorem book_links {C : QAtlas P D M} (h : BookLinked P D M C) (i : I) (x : QNode P D) :
    BinaryOver D M fun a b => PresentsNode P D i a ⟨x.1,(C x).read b⟩ := by
  by_cases e : i = x.1
  · subst i; exact h x
  apply over_congr (over_not (over_all (J := Empty) (R := fun _ _ => True) (fun j => j.elim)))
  intro v
  exact iff_of_false (fun bad => bad (fun j => j.elim))
    (fun g => e (congrArg Sigma.fst g.choose_spec))

theorem book_over [Finite J] {C : QAtlas P D M} (h : BookLinked P D M C) (p : QExpr P J)
    (v : J → QNode P D) (f : ∀ j, (C (v j)).slot → V) :
    Over D M fun a : V → X =>
      p.run D (fun j => ⟨(v j).1,(C (v j)).read (a ∘ f j)⟩) := by
  let t := fun j => (v j).1
  let z := fun (a : V → X) j => (⟨(v j).1,(C (v j)).read (a ∘ f j)⟩ : QNode P D)
  have e : BinaryOver D M (fun b a => Shows P D t b (z a)) :=
    over_all (fun j => over_pre (h (v j)) (Sum.map (Prod.mk j) (f j)))
  apply over_congr (over_ex (over_and e (over_pre (bare_over D (p.code t) M) Sum.inl)))
  intro a
  constructor
  · rintro ⟨b,hb,r⟩
    exact (p.sound D t b (z a) hb).mp r
  intro r
  obtain ⟨s,b,hb⟩ := shows_onto (z a)
  have eq : s = t := shows_tags (v := z a) hb
  subst s
  exact ⟨b,hb,(p.sound D t b (z a) hb).mpr r⟩

theorem book_binary {C : QAtlas P D M} (h : BookLinked P D M C) (p : QExpr P TwoRoles)
    (x y : QNode P D) :
    ReadsTwo (C x) (C y) (fun a b => QBinary p D ⟨x.1,a⟩ ⟨y.1,b⟩) := by
  let f : ∀ j, (C (AtTwo x y j)).slot → (C x).slot ⊕ (C y).slot := by
    rintro (_|_)
    · exact Sum.inl
    exact Sum.inr
  apply over_congr (book_over h p (AtTwo x y) f)
  intro w
  apply iff_of_eq
  apply congrArg (p.run D)
  funext i
  cases i <;> rfl

theorem book_real {C : QAtlas P D M} (h : BookLinked P D M C) (x : X) :
    AllowedPoint D M (C (QReal P D x)) (QReal P D x).2 := by
  let r := fun (u : X) (b : QFiber P D P.real) =>
    PresentsNode P D P.real (fun _ => u) ⟨P.real,b⟩
  refine .image (R := r) (.real x) (over_pre (h (QReal P D x)) (Sum.map (fun _ => ()) id)) ?_
  intro b
  exact ⟨fun g => eq_of_heq (Sigma.mk.inj g.choose_spec).2,by
    rintro rfl; exact ⟨real_code P D x,rfl⟩⟩

end
end SparseFO
