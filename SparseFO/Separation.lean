module
public import SparseFO.Sampling

@[expose] public section
open Filter
namespace SparseFO

variable {L : ℕ → Type} {X I J V : Type} {D : StructureOn L X} {M : Set X}
  {K : Structures L} {a : I → X} {b : J → X}
  {P : Ultrafilter (I → X)} {Q : Ultrafilter (J → X)}

def WithOne (a : I → X) (z : X) : Unit ⊕ I → X := Sum.elim (fun _ => z) a

def TernaryOver (D : StructureOn L X) (M : Set X) (R : (I → X) → (J → X) → X → Prop) :=
  Over D M (fun v : Unit ⊕ (I ⊕ J) → X =>
    R (fun i => v (.inr (.inl i))) (fun j => v (.inr (.inr j))) (v (.inl ())))

theorem binary_flip {R : (I → X) → (J → X) → Prop} (h : BinaryOver D M R) :
    BinaryOver D M (flip R) := over_pre h Sum.swap

theorem independent_symm [Finite I] [Finite J] (low : SingletonBounds K) (mem : K X D)
    (h : IndependentOver D M a b) : IndependentOver D M b a := by
  obtain ⟨U,V,hu,hv,hp⟩ := h
  refine ⟨V,U,hv,hu,fun R hr => ?_⟩
  exact (hp (flip R) (binary_flip hr)).trans (swap_mean low mem U V (binary_flip hr))

theorem lacks_trace [Finite I] [Finite J] (el : ElementaryBase D M) (hp : Traces D M a P)
    (fail : ¬ IndependentOver D M a b) :
    ∃ R, BinaryOver D M R ∧ R a b ∧ ¬ Mean P (fun x => R x b) := by
  classical
  obtain ⟨Q,hq⟩ := traces_exist el b
  by_contra bad
  have all (R : (I → X) → (J → X) → Prop) (hr : BinaryOver D M R) (h : R a b) :
      Mean P (fun x => R x b) := Classical.byContradiction fun no => bad ⟨R,hr,h,no⟩
  apply fail
  refine ⟨P,Q,hp,hq,fun R hr => ?_⟩
  have eq : R a b ↔ Mean P (fun x => R x b) := by
    refine ⟨all R hr,?_⟩
    intro good
    by_contra no
    have h := all (fun x y => ¬R x y) (over_not hr) no
    exact (mean_neg _ _).mp h good
  apply eq.trans
  apply eventually_congr
  apply hp.1.mono
  intro x hx
  have fixed : Over D M (R x) := over_fix hr id hx
  exact hq.2 _ fixed

theorem missing_side [Finite I] [Finite J] (el : ElementaryBase D M) (hp : Traces D M a P)
    (z : X) (fail : ¬ IndependentOver D M a (WithOne b z)) :
    ∃ R, TernaryOver D M R ∧ R a b z ∧ ¬ Mean P (fun x => R x b z) := by
  obtain ⟨F,hf,hit,miss⟩ := lacks_trace el hp fail
  let σ : I ⊕ (Unit ⊕ J) → Unit ⊕ (I ⊕ J) :=
    Sum.elim (fun i => .inr (.inl i)) (Sum.map id Sum.inr)
  refine ⟨fun x y w => F x (WithOne y w),?_,hit,miss⟩
  unfold TernaryOver
  convert over_pre hf σ using 1
  funext t
  have eq : WithOne (fun j => t (.inr (.inr j))) (t (.inl ())) = (t ∘ σ) ∘ Sum.inr := by
    funext v
    rcases v with ⟨⟩|j <;> rfl
  exact congrArg (F ((t ∘ σ) ∘ Sum.inl)) eq

def Isolates (P : Ultrafilter (I → X)) (Q : Ultrafilter (J → X))
    (a : I → X) (b : J → X) (z : X) (R : (I → X) → (J → X) → X → Prop) :=
  R a b z ∧ ¬ Mean P (fun x => R x b z) ∧ ¬ Mean Q (fun y => R a y z) ∧
    ¬ Mean P (fun x => Mean Q (fun y => R x y z))

/-- When the double limit is positive, one parameter from the base removes
that limit while retaining the given positive instance. -/
theorem isolate [Finite I] [Finite J] (el : ElementaryBase D M)
    (hp : Traces D M a P) (hq : Traces D M b Q) (z : X)
    (fa : ¬ IndependentOver D M a (WithOne b z))
    (fb : ¬ IndependentOver D M b (WithOne a z)) :
    ∃ R, TernaryOver D M R ∧ Isolates P Q a b z R := by
  classical
  obtain ⟨F,hf,fa,na⟩ := missing_side el hp z fa
  obtain ⟨G,hg,gb,nb⟩ := missing_side el hq z fb
  let R := fun x y w => F x y w ∧ G y x w
  have hr : TernaryOver D M R :=
    over_and hf (over_pre hg (Sum.map id Sum.swap))
  have left : ¬ Mean P (fun x => R x b z) := fun h => na (Filter.Eventually.mono h fun _ h => h.1)
  have right : ¬ Mean Q (fun y => R a y z) := fun h => nb (Filter.Eventually.mono h fun _ h => h.2)
  by_cases pos : Mean P (fun x => Mean Q (fun y => R x y z))
  · obtain ⟨u,base,miss,hit⟩ := (hp.1.and (((mean_neg _ _).mpr left).and pos)).exists
    let g : Unit ⊕ (I ⊕ J) → I ⊕ (Unit ⊕ (I ⊕ J)) :=
      Sum.elim (fun t => .inr (.inl t))
        (Sum.elim Sum.inl (fun j => .inr (.inr (.inr j))))
    refine ⟨fun x y w => R x y w ∧ ¬R u y w,over_and hr (over_not (over_fix hr g base)),
      ⟨⟨fa,gb⟩,miss⟩,?_,?_,?_⟩
    · exact fun h => left (Filter.Eventually.mono h fun _ h => h.1)
    · exact fun h => right (Filter.Eventually.mono h fun _ h => h.1)
    · intro many
      obtain ⟨x,hx⟩ := Filter.Eventually.exists many
      obtain ⟨_,⟨_,neg⟩,p⟩ := (Filter.Eventually.and hx hit).exists
      exact neg p
  exact ⟨R,hr,⟨fa,gb⟩,left,right,pos⟩

end SparseFO
