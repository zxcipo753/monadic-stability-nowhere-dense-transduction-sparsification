module
public import SparseFO.CellGuards
public import SparseFO.MatrixLimit

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
variable {L T : ℕ → Type} {A X Y I J : Type} {D : StructureOn L Y}
  {E : StructureOn T X} {q : (A → Y) → X} {r : X → Y} {s : SortCodes L T A}
  {M : Set X} {R : (I → X) → (J → X) → X → Prop}

theorem over_guard (h : TernaryOver E M R) : TernaryOver E M (CellGuard R) := by
  have t (a b : Bool) := over_pre h (Sum.map (id : Unit → Unit)
    (Sum.map (Prod.mk a) (Prod.mk b)))
  exact over_and (t false true) (over_and (over_not (t true true)) (over_not (t false false)))

def MarkReal (q : (A → Y) → X) (R : (I → X) → (J → X) → X → Prop)
    (S : Finset Y) (u : I → X) (v : J → X) := ∃ w ∈ S, R u v (q fun _ => w)

theorem no_marked_matrix [Finite A] [Finite I] [Finite J] (p : Presents s D E q r)
    (low : TupleOmission D) (h : TernaryOver E M R) :
    ∃ d, ∀ S, ¬ Shreds (MarkReal q R S) d := by
  let U := I × A
  let V := J × A
  let g : (Unit ⊕ (I ⊕ J)) × A → Unit ⊕ (U ⊕ V) :=
    fun w => Sum.elim Sum.inl (Sum.elim (fun i => .inr (.inl (i,w.2)))
      (fun j => .inr (.inr (j,w.2)))) w.1
  obtain ⟨P,_,f,m,_,e⟩ := over_pre (decoded_over p.down (over_top h)) g
  let φ : RealFO L (Unit ⊕ P) (U ⊕ V) :=
    .ex (I := Unit) (.conj (.mark (.inl ()) (.inl ())) (.subst Sum.inr id f))
  obtain ⟨d,no⟩ := low U V _ φ
  refine ⟨d,?_⟩
  rintro S ⟨a,b,t⟩
  choose u hu using fun i => decode_tuple p.down (a i)
  choose v hv using fun j => decode_tuple p.down (b j)
  apply no (Sum.elim (fun _ => S) m)
  refine ⟨u,v,fun i j => Iff.trans ?_ (t i j)⟩
  have ev (w : Unit → Y) :
      RealSat D f m (Sum.elim w (Sum.elim (u i) (v j))) ↔
      R (a i) (b j) (q fun _ => w ()) := by
    rw [← hu,← hv]
    exact e _
  constructor
  · rintro ⟨w,hw,k⟩
    exact ⟨w (),hw,(ev w).mp k⟩
  rintro ⟨w,hw,k⟩
  exact ⟨Point w,hw,(ev (Point w)).mpr k⟩

theorem real_domain (p : Presents s D E q r) (M : Set X) :
    Over E M (fun v : Unit → X => ∃ w, q (fun _ => w) = v ()) := by
  let g : Unit ⊕ A → Unit ⊕ Unit := Sum.elim Sum.inr (fun _ => .inl ())
  apply over_congr (over_ex (over_pre (bare_over E s.graph M) g))
  intro v
  have t (u : Unit → X) :
      Interp E s.graph (Sum.elim u v ∘ g) ↔ v () = q (fun _ => r (u ())) := by
    have eq : Sum.elim u v ∘ g = Sum.elim (Point (v ())) (fun _ => u ()) := by
      funext x; cases x <;> rfl
    rw [eq]
    exact p.graph _ _
  constructor
  · rintro ⟨u,h⟩
    exact ⟨_,((t u).mp h).symm⟩
  rintro ⟨w,hw⟩
  obtain ⟨u,rfl⟩ := p.up.onto w
  exact ⟨u,(t u).mpr hw.symm⟩

theorem split_unless_grid [Finite A] [Finite I] [Finite J]
    (p : Presents s D E q r) (low : TupleOmission D) (el : ElementaryBase E M)
    {x : I → X} {y : J → X} {z : X} (fs : FinSatOver E M x y)
    (test : TernaryOver E M R) (hit : R x y z)
    (miss : ∀ b, InBase M b → ¬ R b y z)
    (both : ∀ b, InBase M b → ∀ w ∈ M, ¬ R b y w)
    (real : ∀ a b w, R a b w → ∃ t, q (fun _ => t) = w) : False := by
  obtain ⟨d,ban⟩ := no_marked_matrix p low (over_guard test)
  let e := Fintype.equivFin (Fin d → Prop)
  obtain ⟨a,b,c,h,t⟩ := isolated_cells el fs test hit miss both (Fintype.card (Fin d → Prop)) d
  have pts (i j) : ∃ u, q (fun _ => u) = c (e i) j := by
    obtain ⟨v,w,f⟩ := (h (e i) j).2
    exact real v w _ f
  choose u hu using pts
  let S := (univ.filter (fun x : (Fin d → Prop) × Fin d => x.1 x.2)).image
    (fun x => u x.1 x.2)
  apply ban S
  refine ⟨a ∘ e,b,fun i j => ?_⟩
  constructor
  · rintro ⟨w,hw,g⟩
    obtain ⟨⟨k,l⟩,m,rfl⟩ := mem_image.mp hw
    dsimp only at g
    rw [hu] at g
    obtain ⟨eq,rfl⟩ := (t (e i) j (e k) l).mp g
    exact e.injective eq ▸ (mem_filter.mp m).2
  intro f
  refine ⟨u i j,mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,f⟩,rfl⟩,?_⟩
  rw [hu]
  exact (t _ _ _ _).mpr ⟨rfl,rfl⟩

theorem real_split [Finite A] (p : Presents s D E q r)
    (low : TupleOmission D) (el : ElementaryBase E M) (w : Y) :
    Splittable E M (q fun _ => w) := by
  let z := q fun _ => w
  intro I J _ _ x y fs
  by_contra no
  obtain ⟨l,u⟩ := not_or.mp no
  unfold FinSatOver at l u
  push Not at l u
  obtain ⟨F,hf,f,m⟩ := l
  obtain ⟨G,hg,g,n⟩ := u
  let R := fun a b t => (∃ v, q (fun _ => v) = t) ∧ F (WithOne a t) b ∧ G a (WithOne b t)
  have test : TernaryOver E M R := by
    apply over_and (over_pre (real_domain p M) Sum.inl)
    have a := over_pre hf (Sum.elim (Sum.elim Sum.inl (fun i => .inr (.inl i)))
      (fun j => .inr (.inr j)) : (Unit ⊕ I) ⊕ J → Unit ⊕ (I ⊕ J))
    have b := over_pre hg (Sum.elim (fun i => .inr (.inl i))
      (Sum.elim Sum.inl (fun j => .inr (.inr j))) : I ⊕ (Unit ⊕ J) → Unit ⊕ (I ⊕ J))
    apply over_congr (over_and a b)
    intro v
    have eq {B : Type} (s : B → I ⊕ J) :
        WithOne (v ∘ Sum.inr ∘ s) (v (.inl ())) =
          v ∘ Sum.elim Sum.inl (Sum.inr ∘ s) := by
      funext i; cases i <;> rfl
    exact and_congr (congrArg (fun t => F t (v ∘ Sum.inr ∘ Sum.inr)) (eq Sum.inl).symm |> iff_of_eq)
      (congrArg (G (v ∘ Sum.inr ∘ Sum.inl)) (eq Sum.inr).symm |> iff_of_eq)
  apply split_unless_grid p low el fs test (z := z) ⟨⟨w,rfl⟩,f,g⟩
  · exact fun b hb e => n b hb e.2.2
  · intro b hb t ht e
    exact m (WithOne b t) (by rintro (_|i); exact ht; exact hb i) e.2.1
  exact fun _ _ _ h => h.1

end SparseFO
