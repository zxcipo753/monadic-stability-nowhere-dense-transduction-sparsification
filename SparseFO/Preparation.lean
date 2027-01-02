module
public import SparseFO.SmallPair
public import SparseFO.Agreement

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {X I : Type} {D : StructureOn L X} {M : Set X}
  {x : I → X} {K : Structures L}

theorem bare_over (D : StructureOn L X) (p : Bare L I) (M : Set X) : Over D M (Interp D p) :=
  ⟨Empty,inferInstance,p,Empty.elim,fun j => j.elim,fun _ => Iff.rfl⟩

theorem tuple_bare {Y : Type} {E : StructureOn L Y} {y : I → Y}
    (h : SameTuple D x E y) (p : Bare L I) : Interp D p x ↔ Interp E p y := by
  have e {W : Type} : (Empty.elim : Empty → Finset W) = fun _ => ∅ := funext fun u => u.elim
  simpa only [Interp,e] using h Empty p

theorem raise_stream [Nonempty X] {A : Type} (U : Ultrafilter A)
    {s : StreamIndex → X} {p q : Ultrafilter X} (h : FullStream D M s (PairFilters p q)) :
    FullStream (PowerModel D U) (DiagonalAt U '' M) (DiagonalAt U ∘ s)
      (PairFilters (p.map (DiagonalAt U)) (q.map (DiagonalAt U))) := by
  have eq : PairFilters (p.map (DiagonalAt U)) (q.map (DiagonalAt U)) =
      fun i => (PairFilters p q i).map (DiagonalAt U) := by
    funext i; rcases i with ⟨_|_,_⟩ <;> rfl
  rw [eq]
  refine ⟨⟨fun i => ?_,?_⟩,?_⟩
  · simp only [Mean,Ultrafilter.coe_map,eventually_map]
    exact Eventually.mono (h.1.1 i) (fun _ g => ⟨_,g,rfl⟩)
  · intro n f inj R hr
    obtain ⟨S,hs,e⟩ := power_down U hr
    have same : (fun a => R (DiagonalAt U ∘ a)) = S :=
      funext fun a => propext ((e (fun _ => a)).trans (mean_const U _))
    refine ((e (fun _ => s ∘ f)).trans (mean_const U _)).trans
      ((h.1.2 _ f inj S hs).trans ?_)
    rw [← same]
    exact (ordered_map (DiagonalAt U) n (PairFilters p q ∘ f) R).symm
  intro n m f g hf hg sep R hr
  obtain ⟨S,hs,e⟩ := power_down U hr
  let G := fun a b => S (Sum.elim a b)
  have test : BinaryOver D M G := by
    have eta (v : Fin n ⊕ Fin m → X) : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v :=
      by funext i; cases i <;> rfl
    simpa only [BinaryOver,G,eta] using hs
  have same (a b) : R (DiagonalAt U ∘ a) (DiagonalAt U ∘ b) ↔ G a b :=
    (e (fun _ => Sum.elim a b)).trans (mean_const U _)
  refine (same _ _).trans ((h.2 _ _ f g hf hg sep G test).trans ?_)
  symm
  apply (ordered_map (DiagonalAt U) n (PairFilters p q ∘ f) _).trans
  apply iff_of_eq
  apply congrArg (OrderedMean X n (PairFilters p q ∘ f))
  funext a
  apply propext
  apply (ordered_map (DiagonalAt U) m (PairFilters p q ∘ g) _).trans
  rw [show (fun b => R (DiagonalAt U ∘ a) (DiagonalAt U ∘ b)) = G a from
    funext fun b => propext (same a b)]

structure Prepared (L : ℕ → Type) (I : Type) where
  space : Type
  full : StructureOn L space
  tuple : I → space
  base : Set space
  count : base.Countable
  elem : ElementaryBase full base
  role : Bool → I
  inj : Injective role
  fixed : ∀ j, j ∉ Set.range role → tuple j ∈ base
  seq : StreamIndex → space
  start : ∀ c, seq (c,0) = tuple (role c)
  outside : ∀ c, seq (c,0) ∉ base
  product : ∃ p q, FullStream full base seq (PairFilters p q)

theorem prepare_pair [∀ n, Countable (L n)] [Finite I] [Nontrivial I]
    (law : ComponentTheory D) (free : AllFree K D x) :
    ∃ A : Prepared L I, Enlargement D A.full ∧ SameTuple D x A.full A.tuple := by
  obtain ⟨Y,E,y,N,i,j,ext,same,el,ne,sep,fixed⟩ := two_positions law free
  let _ : Nonempty Y := ⟨y i⟩
  let B := Set.range y ∩ N
  have small : B.Countable := (Set.countable_range y).mono Set.inter_subset_left
  obtain ⟨M,sub,_,c,e,t⟩ := narrow_pair el sep small Set.inter_subset_right
  obtain ⟨U,p,q,a,b,h,_⟩ := stream_pairs (law ext).1 t.2.2
  let r := fun d : Bool => if d then j else i
  have one : Injective r := by
    rintro (_|_) (_|_) <;> simp [r,ne,ne.symm]
  have g (k) (hk : k ∉ Set.range r) : DiagonalAt U (y k) ∈ DiagonalAt U '' M :=
    ⟨_,sub ⟨⟨k,rfl⟩,fixed k (fun u => hk ⟨false,u.symm⟩) (fun u => hk ⟨true,u.symm⟩)⟩,rfl⟩
  let A : Prepared L I := ⟨_,_,DiagonalAt U ∘ y,_,c.image _,power_base U e,
    r,one,g,StreamValues U,(by rintro (_|_); exact a; exact b),by
      rintro (_|_)
      · rw [a]; exact diag_out _ t.1
      rw [b]; exact diag_out _ t.2.1,⟨p,q,h⟩⟩
  refine ⟨A,.step ext U,tuple_trans same ?_⟩
  intro P _ φ
  exact ((power_truth (D := E) U φ (fun _ => ∅) (fun _ _ => ∅)
    (fun _ _ => by simp [mean_const]) (fun _ => y)).trans (mean_const U _)).symm

theorem narrow_identification [Finite I] [∀ n, Countable (L n)]
    (R : Bool → Expansion L T) [∀ i, Nonempty (R i).space]
    (v : ∀ i, I → (R i).space) (B : Regions R) (s : ∀ i, StreamIndex → (R i).space)
    (small : ∀ i, (B i).Countable)
    (pointed : ∀ i, InBase (PublicSet (R i)) (v i))
    (agree : ∀ p : Bare T I, Expressed (R false) p (v false) ↔ Expressed (R true) p (v true))
    (vis : ∀ i, InBase (PublicSet (R i)) (s i))
    (streams : ∀ i, ∃ p q, FullStream (R i).full (B i) (s i) (PairFilters p q)) :
    ∃ (U : Ultrafilter ℕ) (S : Regions (fun i => Big (R i) U)),
      (∀ i, ElementaryBase (Big (R i) U).full (S i) ∧ DiagonalAt U '' B i ⊆ S i ∧
        InBase (S i) (DiagonalAt U ∘ s i)) ∧
      Identifies (Big (R false) U) (Big (R true) U) (S false) (S true)
        (Raised U (Pointing (R false) (R true) (v false) (v true))) ∧
      ∀ i j, Identifies (Big (R i) U) (Big (R i) U) (S i) (S i)
        (Raised U (Motion (R i) (B i) (s i (j.1,0)) (s i j))) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let A := fun i => Big (R i) U
  let _ : ∀ i, Nonempty (A i).space := fun i => ⟨DiagonalAt U (Classical.ofNonempty : (R i).space)⟩
  have sat (i) : Saturated (A i).full := saturated_power (Ultrafilter.of_le _) (R i).full
  have h : ∀ k, Narrow (R (Source k)) (R (Target k)) (InitialMaps R v B s k) := by
    rintro (_|⟨i,j⟩)
    · exact ⟨Set.countable_range _,pointed_match (pointed _) (pointed _) agree⟩
    obtain ⟨p,q,h⟩ := streams i
    exact ⟨(((small i).mono Set.inter_subset_left).image _).insert _,stream_match h (vis i) j⟩
  let start : Regions A := fun i => DiagonalAt U '' B i ∪ Set.range (DiagonalAt U ∘ s i)
  have c (i) : (start i).Countable :=
    ((small i).image _).union (Set.countable_range _)
  obtain ⟨S,t,g⟩ := common_domains (a := Source) (b := Target) sat c
    (G := fun k => Raised U (InitialMaps R v B s k)) (fun k => raised_graph U (h k))
  exact ⟨U,S,fun i => ⟨(t i).2.2,fun _ x => (t i).1 (Or.inl x),
    fun j => (t i).1 (Or.inr ⟨j,rfl⟩)⟩,g none,fun i j => g (some (i,j))⟩

end SparseFO
