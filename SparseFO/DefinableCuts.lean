module
public import SparseFO.FiniteCuts
public import SparseFO.FiniteTests

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X I J : Type} {D : StructureOn L X} {M : Set X}
    {E : X → X → Prop} {r : ℕ} {x y : X}

def NamedSet (D : StructureOn L X) (M : Set X) (S : Finset X) :=
  Over D M (fun a : Unit → X => a () ∈ S)

def InClosure (D : StructureOn L X) (M : Set X) (x : X) :=
  ∃ S, NamedSet D M S ∧ x ∈ S

theorem named_mem {S : Finset X} (h : NamedSet D M S) (i : I) :
    Over D M (fun a : I → X => a i ∈ S) :=
  over_pre h (fun _ => i)

theorem closure_mem (h : x ∈ M) : InClosure D M x := by
  refine ⟨{x},⟨Unit,inferInstance,.mark () (),fun _ => {x},?_,fun _ => Iff.rfl⟩,mem_singleton_self _⟩
  simpa using h

theorem closure_cover {A : Set X} (fin : A.Finite) (sub : ∀ x ∈ A, InClosure D M x) :
    ∃ S, NamedSet D M S ∧ ∀ x ∈ A, x ∈ S := by
  induction A, fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨∅,⟨Empty,inferInstance,.neg (.eq () ()),Empty.elim,fun p => p.elim,
        fun _ => by simp [RealSat]⟩,by simp⟩
  | @insert x A _ _ ih =>
    obtain ⟨S,h,m⟩ := sub x (Set.mem_insert _ _)
    obtain ⟨T,g,k⟩ := ih (fun y hy => sub y (Set.mem_insert_of_mem _ hy))
    exact ⟨S ∪ T,over_congr (over_or h g) (fun _ => mem_union.symm),
      fun y hy => mem_union.mpr ((Set.mem_insert_iff.mp hy).imp (fun e : y = x => e.symm ▸ m) (k y))⟩

theorem over_edge (h : PairTest D M E) (x y : I) :
    Over D M (fun a : I → X => E (a x) (a y)) :=
  over_slice h (fun _ => x) (fun _ => y)

theorem over_equal (D : StructureOn L X) (M : Set X) (i j : I) :
    Over D M (fun a : I → X => a i = a j) :=
  larger_base (plain_eq D i j) (Set.empty_subset _)

def VariableSet (D : StructureOn L X) (M : Set X) (P : (I → X) → X → Prop) :=
  ∀ {J : Type} (f : I → J) (i : J), Over D M (fun a : J → X => P (a ∘ f) (a i))

theorem path_over (h : PairTest D M E) {P : (I → X) → X → Prop}
    (hp : VariableSet D M P) (r : ℕ) (f : I → J) (i j : J) :
    Over D M (fun a : J → X => Within E (P (a ∘ f)) (a i) r (a j)) := by
  induction r generalizing J with
  | zero => exact over_and (hp f i) (over_equal D M i j)
  | succ r ih =>
    let t : J → Unit ⊕ J := Sum.inr
    let z : Unit ⊕ J := .inl ()
    have step := over_ex (over_and (ih (t ∘ f) (t i) z) (over_edge h z (t j)))
    apply over_congr (over_or (ih f i j) (over_and (hp f j) step))
    intro a
    rw [Within]
    refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
    exact ⟨fun ⟨v,g⟩ => ⟨v (),g⟩,fun ⟨x,g⟩ => ⟨Point x,g⟩⟩

theorem interior_over (h : PairTest D M E) {P : (I → X) → X → Prop}
    (hp : VariableSet D M P) (r : ℕ) (i j : I) :
    Over D M (fun a : I → X => InteriorPath E r (P a) (a i) (a j)) := by
  let t : I → Bool ⊕ I := Sum.inr
  let u : Bool ⊕ I := .inl false
  let v : Bool ⊕ I := .inl true
  apply over_congr (over_ex (over_and (over_edge h (t i) u)
    (over_and (path_over h hp r t u v) (over_edge h v (t j)))))
  exact fun _ => ⟨fun ⟨b,g⟩ => ⟨b false,b true,g⟩,
    fun ⟨a,b,g⟩ => ⟨(fun c => if c then b else a),g⟩⟩

theorem cut_over (h : PairTest D M E) (r : ℕ) (I : Type) [Finite I] (x y z : J) :
    Over D M (fun a : J → X => EssentialCut E r (a x) (a y) I (a z)) := by
  let P := fun (a : I ⊕ J → X) w => ∀ i, w ≠ a (.inl i)
  have hp : VariableSet D M P := fun f j => over_all (fun i =>
    over_not (over_equal D M j (f (.inl i))))
  have hq : VariableSet D M (fun a w => w = a (.inr z) ∨ P a w) :=
    fun f j => over_or (over_equal D M j (f (.inr z))) (hp f j)
  exact over_ex (over_and (over_not (interior_over h hp r (.inr x) (.inr y)))
    (interior_over (P := fun a w => w = a (.inr z) ∨ P a w) h hq r (.inr x) (.inr y)))

/-- Range both endpoint parameters over their individual finite defining sets.
This avoids any choice of names for conjugate endpoints. -/
theorem cut_closure (h : PairTest D M E) (a : InClosure D M x) (b : InClosure D M y)
    {z : X} [Fintype I] (hit : EssentialCut E r x y I z) : InClosure D M z := by
  obtain ⟨S,s,u⟩ := a
  obtain ⟨T,t,v⟩ := b
  let l : Bool ⊕ Unit := .inl false
  let k : Bool ⊕ Unit := .inl true
  let W := fun w : X => ∃ i ∈ S, ∃ j ∈ T, EssentialCut E r i j I w
  have hw : Over D M (fun d : Unit → X => W (d ())) := by
    apply over_congr (over_ex (over_and (named_mem s l)
      (over_and (named_mem t k) (cut_over h r I l k (.inr ())))))
    exact fun _ => ⟨fun ⟨p,m,n,e⟩ => ⟨p false,m,p true,n,e⟩,
      fun ⟨i,m,j,n,e⟩ => ⟨(fun c => if c then j else i),m,n,e⟩⟩
  choose C hc using fun i j => cut_finite E r i j I
  let F := S.biUnion fun i => T.biUnion (C i)
  have incl (w) (g : W w) : w ∈ F := by
    obtain ⟨i,m,j,n,e⟩ := g
    exact mem_biUnion.mpr ⟨i,m,mem_biUnion.mpr ⟨j,n,hc i j _ e⟩⟩
  have eq (w) : W w ↔ w ∈ F.filter W :=
    ⟨fun g => mem_filter.mpr ⟨incl w g,g⟩,fun g => (mem_filter.mp g).2⟩
  exact ⟨F.filter W,over_congr hw (fun _ => eq _),(eq z).mp ⟨x,u,y,v,hit⟩⟩

theorem closure_bridges (h : PairTest D M E) (a : InClosure D M x) (b : InClosure D M y)
    (w : InteriorPath E r (fun z => ¬ InClosure D M z) x y) :
    ManyBridges E (r+1) x y := by
  intro F
  have free : ¬ BlocksAll E r x y F := by
    intro block
    obtain ⟨T,hit,all⟩ := essential_subset block
    exact hit (interior_mono w fun z out m => out (cut_closure h a b (all z m)))
  obtain ⟨u,v,e,p,t⟩ := Classical.byContradiction free
  obtain ⟨S,m,out,reach⟩ := finite_walk (P := {z | z ∉ F}) e p
  exact ⟨S,⟨reach,v,m,t⟩,disjoint_left.mpr fun _ hz => out _ hz⟩

end SparseFO
