module
public import SparseFO.FromAccess

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {U B I X Y : Type} {o : Observation L T U B I}
  {D : StructureOn L X} {E : StructureOn L Y} {x : I → X} {y : I → Y}
  {S : Set X} {Z : Set Y}

def Matches (o : Observation L T U B I) (D : StructureOn L X) (x : I → X)
    (E : StructureOn L Y) (y : I → Y) :=
  ∀ p : Bare T I, Expressed (ExpansionOf o D) p x ↔ Expressed (ExpansionOf o E) p y

theorem share_access (hs : ElementaryBase D S) (hz : ElementaryBase E Z)
    {G : Set (X × Y)}
    (same : Identifies (ExpansionOf o D) (ExpansionOf o E) S Z G) :
    ∃ (W : Type) (H : Facts U B Empty W) (a : Access o D S H) (b : Access o E Z H),
      ∀ z ∈ G, ∃ w, AccessPoint a w = z.1 ∧ AccessPoint b w = z.2 := by
  obtain ⟨e,fix,keep⟩ := identifies_rel same
  let W := ↥(VisiblePart (ExpansionOf o D) S)
  let H : Facts U B Empty W :=
    ⟨fun u w => (Records o D).unary u w.val,
      fun t v w => (Records o D).binary t v.val w.val,Empty.elim⟩
  let a : Access o D S H := ⟨Equiv.refl _,hs,fun _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  have un (u w) : H.unary u w ↔ (Records o E).unary u (e w).val :=
    keep 1 (o.un u) (fun _ => w)
  have bi (t v w) : H.binary t v w ↔ (Records o E).binary t (e v).val (e w).val := by
    have h := keep 2 (o.bi t) (fun j => if j = 0 then v else w)
    have f : Subtype.val ∘ (fun i : Fin 2 => if i = 0 then v else w) =
        fun i => if i = 0 then v.val else w.val := by
      funext i; by_cases g : i = 0 <;> simp [g]
    have g : Subtype.val ∘ e ∘ (fun i : Fin 2 => if i = 0 then v else w) =
        fun i => if i = 0 then (e v).val else (e w).val := by
      funext i; by_cases g : i = 0 <;> simp [g]
    unfold Reduct at h
    erw [f,g] at h
    exact h
  exact ⟨W,H,a,⟨e,hz,un,bi⟩,fix⟩

theorem role_transfer (h : SameTuple D x E y) (orig : OnRoles o D x) :
    OnRoles o E y := by
  intro i
  have t := tuple_bare h (.subst id (fun _ => i) (o.role i))
  simp only [Interp,RealSat,comp_id] at t
  exact t.mp (orig _)

variable [DecidableEq I]

def Admissible (o : Observation L T U B I) (D : StructureOn L X) :=
  ComponentTheory D ∧ ∀ {Y : Type} {E : StructureOn L Y}, Enlargement D E → Encodes o E

theorem admissible_up (h : Admissible o D) (g : Enlargement D E) : Admissible o E :=
  ⟨enlarge_law h.1 g,fun t => h.2 (enlarge_trans g t)⟩

variable [Finite I] [Finite B] [∀ n, Countable (L n)]

theorem prepared_agreement (P : Bool → Prepared L I)
    (ok : ∀ i, Admissible o (P i).full) (orig : ∀ i, OnRoles o (P i).full (P i).tuple)
    (matchP : Matches o (P false).full (P false).tuple (P true).full (P true).tuple) :
    Interp (P false).full o.relation (P false).tuple ↔
      Interp (P true).full o.relation (P true).tuple := by
  let R := fun i => ExpansionOf o (P i).full
  let _ : ∀ i, Nonempty (P i).space := fun i => ⟨(P i).seq (false,0)⟩
  let _ : ∀ i, Nonempty (R i).space := fun i => ⟨(P i).seq (false,0)⟩
  have vis (i) : InBase (Public o (P i).full) (P i).seq := by
    rintro ⟨c,n⟩
    exact ((ok i).2 .self).publicRole _ _ (on_stream o.role _ (orig i) c n)
  obtain ⟨V,S,base,main,maps⟩ := narrow_identification R (fun i => (P i).tuple)
    (fun i => (P i).base) (fun i => (P i).seq) (fun i => (P i).count)
    (fun i j => ((ok i).2 .self).publicRole _ _ (orig i j)) matchP vis (fun i => (P i).product)
  let G := Raised V (Pointing (R false) (R true) (P false).tuple (P true).tuple)
  obtain ⟨W,H,a,b,g⟩ := share_access (o := o) (D := PowerModel (P false).full V)
    (E := PowerModel (P true).full V) (G := G) (base false).1 (base true).1 main
  have both (i) : ∃ w, AccessPoint a w = DiagonalAt V ((P false).tuple i) ∧
      AccessPoint b w = DiagonalAt V ((P true).tuple i) :=
    g _ ⟨_,⟨i,rfl⟩,rfl⟩
  choose w l r using both
  have up (i) : Admissible o (PowerModel (P i).full V) :=
    admissible_up (ok i) (.step .self V)
  obtain ⟨u⟩ := access_frame (A := P false) (x := w) a ((up false).2 .self)
    (ok false).1 (orig false) (vis false) (base false).2.1 (base false).2.2 l (maps false)
  obtain ⟨v⟩ := access_frame (A := P true) (x := w) b ((up true).2 .self)
    (ok true).1 (orig true) (vis true) (base true).2.1 (base true).2.2 r (maps true)
  let _ : Nonempty (PowerSpace V (P false).space) := ⟨DiagonalAt V ((P false).seq (false,0))⟩
  exact frame_agreement u v (records_sparse a (up false).1 (fun t =>
    ((up false).2 (.step .self t)).sparse)) (access_bound a ((up false).1 .self).1)

variable [Nontrivial I] {K : Structures L}

/-- Agreement from the free pointed tuples themselves. -/
theorem agreement (h : Admissible o D) (g : Admissible o E)
    (a : OnRoles o D x) (b : OnRoles o E y)
    (f : AllFree K D x) (t : AllFree K E y) (eq : Matches o D x E y) :
    Interp D o.relation x ↔ Interp E o.relation y := by
  obtain ⟨A,ea,ta⟩ := prepare_pair h.1 f
  obtain ⟨B',eb,tb⟩ := prepare_pair g.1 t
  let P : Bool → Prepared L I := fun i => if i then B' else A
  have ok : ∀ i, Admissible o (P i).full := by
    rintro (_|_)
    · exact admissible_up h ea
    exact admissible_up g eb
  have orig : ∀ i, OnRoles o (P i).full (P i).tuple := by
    rintro (_|_)
    · exact role_transfer ta a
    exact role_transfer tb b
  have m : Matches o A.full A.tuple B'.full B'.tuple := fun p =>
    (tuple_bare ta (Relative o.view p)).symm.trans ((eq p).trans (tuple_bare tb (Relative o.view p)))
  exact (tuple_bare ta o.relation).trans ((prepared_agreement P ok orig m).trans
    (tuple_bare tb o.relation).symm)

end SparseFO
