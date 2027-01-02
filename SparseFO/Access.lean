module
public import SparseFO.Observation

@[expose] public section
open Function Filter
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {U B I X Y : Type} {n : ℕ} {o : Observation L T U B I}
  {D : StructureOn L Y} {H : Facts U B Empty X} {S Z : Set Y}

structure Access (o : Observation L T U B I) (D : StructureOn L Y) (S : Set Y)
    (H : Facts U B Empty X) where
  map : X ≃ ↥(VisiblePart (ExpansionOf o D) S)
  elem : ElementaryBase D S
  unary : ∀ u x, H.unary u x ↔ (Records o D).unary u (map x).val
  binary : ∀ b x y, H.binary b x y ↔ (Records o D).binary b (map x).val (map y).val

def AccessPoint (a : Access o D S H) (x : X) : Y := (a.map x).val

def PublicTable (o : Observation L T U B I) (H : Facts U B Empty X) : VisibleTable H I :=
  ⟨o.tag,fun x => Sat H o.answer (x ∘ o.args),o.n,o.args,o.answer,fun _ => Iff.rfl⟩

variable (a : Access o D S H)

theorem access_injective : Injective (AccessPoint a) :=
  fun _ _ e => a.map.injective (Subtype.ext e)

theorem read_access {y} (s : y ∈ S) (v : y ∈ Public o D) :
    ∃ x, AccessPoint a x = y :=
  ⟨a.map.symm ⟨y,s,v⟩,congrArg Subtype.val (a.map.apply_symm_apply _)⟩

theorem access_truth (φ : Sentence U B Empty n) (v : Fin n → X) :
    Sat H φ v ↔ Expressed (ExpansionOf o D) (VisibleTest o φ) (AccessPoint a ∘ v) := by
  have emp {W : Type} : (Empty.elim : Empty → Finset W) ∘ (Empty.elim : Empty → Empty) =
      Empty.elim := funext fun k => k.elim
  induction φ with
  | eq i j => exact (access_injective a).eq_iff.symm
  | unary u i =>
    simp only [VisibleTest,Expressed,ExpansionOf,Relative,RealSat,Interp,emp]
    exact a.unary u _
  | binary b i j =>
    simp only [VisibleTest,Expressed,ExpansionOf,Relative,RealSat,Interp,emp]
    have eq : (AccessPoint a ∘ v) ∘ (fun k : Fin 2 => if k = 0 then i else j) =
        fun k => if k = 0 then AccessPoint a (v i) else AccessPoint a (v j) := by
      funext k; split <;> simp_all
    rw [eq]
    exact a.binary b _ _
  | bit z => exact z.elim
  | neg _ ih => exact not_congr (ih _)
  | conj _ _ ih jh => exact and_congr (ih _) (jh _)
  | @ex n φ ih =>
    rw [Sat,VisibleTest,visible_ex]
    let f : Fin (n+1) → Unit ⊕ Fin n := Fin.cases (.inl ()) Sum.inr
    let q := RealFO.subst id f (VisibleTest o φ)
    let y := AccessPoint a ∘ v
    have eval (x) : Expressed (ExpansionOf o D) q (Sum.elim (Point (AccessPoint a x)) y) ↔
        Sat H φ (Fin.cons x v) := by
      rw [visible_sub]
      have eq : Sum.elim (Point (AccessPoint a x)) y ∘ f =
          AccessPoint a ∘ Fin.cons x v := by
        funext j; cases j using Fin.cases <;> rfl
      exact (iff_of_eq (congrArg (Expressed (ExpansionOf o D) (VisibleTest o φ)) eq)).trans
        (ih _).symm
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨_,fun _ => (a.map x).property.2,(eval x).mpr hx⟩
    rintro ⟨w,hw,t⟩
    let R (z : Unit → Y) := Interp D o.view.dom z ∧
      Expressed (ExpansionOf o D) q (Sum.elim z y)
    have test : Over D S R :=
      over_and (bare_over D _ _) (over_congr (over_fix (bare_over D (Relative o.view q) _) Sum.swap
        (a := y) (fun i => (a.map (v i)).property.1)) (fun z => by
          rw [show Sum.elim y z ∘ Sum.swap = Sum.elim z y by funext i; cases i <;> rfl]
          exact Iff.rfl))
    obtain ⟨z,hz,u,g⟩ := a.elem _ _ test ⟨w,hw (),t⟩
    obtain ⟨x,e⟩ := read_access a (hz ()) u
    have eq : Point (AccessPoint a x) = z := funext fun _ => e
    exact ⟨x,(eval x).mp ((congrArg (fun w : Unit → Y =>
      Expressed (ExpansionOf o D) q (Sum.elim w y)) eq).mpr g)⟩

theorem access_answers (v : I → X) :
    (PublicTable o H).bit v ↔ OutputTest o D (AccessPoint a ∘ v) :=
  access_truth a _ _

def AccessBase (a : Access o D S H) (Z : Set Y) := AccessPoint a ⁻¹' Z

theorem presentation_over (o : Observation L T U B I) (D : StructureOn L Y) (Z : Set Y)
    (i : I) : BinaryOver D Z (fun v (y : Unit → Y) => PresentedBy o D i v (y ())) := by
  have eta (w : Fin o.k ⊕ Unit → Y) : Sum.elim (w ∘ Sum.inl) (Point (w (.inr ()))) = w :=
    by funext k; cases k <;> rfl
  simp only [BinaryOver,PresentedBy,comp_apply,eta]
  exact bare_over _ _ _

variable [DecidableEq I]

def OriginalTag (o : Observation L T U B I) (D : StructureOn L Y) (i : I) (z : Y) :=
  Interp D (o.role i) (Point z)

noncomputable def private_reading (enc : Encodes o D) (el : ElementaryBase D Z) (sub : Z ⊆ S) :
    Reading (PublicTable o H) (AccessBase a Z) (Interp D o.relation) o.k o.l where
  read := AccessPoint a
  named i := {y | y ∈ Z ∧ OriginalTag o D i y}
  presents i p x := PresentedBy o D i p.val (AccessPoint a x)
  tagged i _ x t := (a.unary _ x).mpr (enc.tag i _ _ t).2
  base := by
    intro i p h
    obtain ⟨y,g⟩ := enc.names i p (fun j => (h j).2)
    obtain ⟨w,hw,t⟩ := el Unit _ (over_fix (presentation_over o D Z i) id
      (a := p.val) (fun j => (h j).1)) ⟨Point y,g⟩
    obtain ⟨x,e⟩ := read_access a (sub (hw ())) (enc.tag _ _ _ t).1
    exact ⟨x,show AccessPoint a x ∈ Z by rw [e]; exact hw (),by rw [e]; exact t⟩
  onto := by
    intro i x hx
    obtain ⟨v,g⟩ := enc.reps i _ (a.map x).property.2 ((a.unary _ _).mp hx)
    obtain ⟨w,_,t⟩ := a.elem _ _
      (over_fix (binary_flip (presentation_over o D S i)) id
        (a := Point (AccessPoint a x)) (fun _ => (a.map x).property.1)) ⟨v,g⟩
    exact ⟨⟨w,enc.valid _ _ _ t⟩,t⟩
  evaluates := by
    intro x t nd non mark u hu
    refine (access_answers a x).trans (enc.correct _ (fun i => (a.map _).property.2)
      t nd non (fun i => (mark i).trans (a.unary _ _)) u ?_)
    intro i hi
    obtain ⟨p,g,e⟩ := hu i hi
    rw [← e]
    exact g

end SparseFO
