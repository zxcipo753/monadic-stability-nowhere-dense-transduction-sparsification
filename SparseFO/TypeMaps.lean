module
public import SparseFO.FiniteTests

@[expose] public section
open Filter Function Finset
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X I J : Type} {D : StructureOn L X} {M : Set X}
    {G H : Set (X × X)} {x y : X}

def TypeMap (D : StructureOn L X) (M : Set X) (G : Set (X × X)) :=
  ∀ {I : Type} [Finite I] (a b : I → X), (∀ i, (a i,b i) ∈ G) →
    ∀ R, Over D M R → (R a ↔ R b)

theorem type_reverse (f : TypeMap D M G) : TypeMap D M (Rev G) :=
  fun a b m R h => (f b a (fun i => rev_test.mp (m i)) R h).symm

theorem map_singleton (e : ∀ R, Over D M R → (R (Point x) ↔ R (Point y))) :
    TypeMap D M {(x,y)} := by
  intro I _ a b g R h
  have l : Point x ∘ (fun _ : I => ()) = a :=
    funext fun i => (congrArg Prod.fst (show (a i,b i) = (x,y) from g i)).symm
  have r : Point y ∘ (fun _ : I => ()) = b :=
    funext fun i => (congrArg Prod.snd (show (a i,b i) = (x,y) from g i)).symm
  simpa only [l,r] using e _ (over_pre h (fun _ => ()))

def ExtendType (D : StructureOn L X) (M : Set X) (G : Set (X × X)) (x : X) :=
  {R : (Unit → X) → Prop | ∃ (I : Type) (_ : Finite I) (a b : I → X), ∃ T,
    (∀ i, (a i,b i) ∈ G) ∧ BinaryOver D M T ∧ T (Point x) a ∧ ∀ v, R v ↔ T v b}

theorem type_extension (sat : Saturated D) (small : M.Countable) (c : G.Countable)
    (f : TypeMap D M G) (x : X) : ∃ y, TypeMap D M (insert (x,y) G) := by
  let S := ExtendType D M G x
  have fo : ∀ R ∈ S, Over D (M ∪ Prod.snd '' G) R := by
    rintro R ⟨I,_,a,b,T,g,h,_,e⟩
    have base : InBase (M ∪ Prod.snd '' G) b := fun i => Or.inr ⟨_,g i,rfl⟩
    exact over_congr (over_fix (binary_flip (larger_base h Set.subset_union_left)) id base)
      (fun v => (e v).symm)
  have fin (t : Finset ↥S) : ∃ v, ∀ i ∈ t, i.val v := by
    have each (i : ↥t) : ∃ (I : Type) (_ : Finite I) (a b : I → X), ∃ T,
        (∀ j, (a j,b j) ∈ G) ∧ BinaryOver D M T ∧ T (Point x) a ∧ ∀ v, i.val.val v ↔ T v b :=
      i.val.property
    choose I fi a b T g h hit eq using each
    let _ : ∀ i, Finite (I i) := fi
    let J := Σ i, I i
    let A := fun j : J => a j.1 j.2
    let B := fun j : J => b j.1 j.2
    have test := over_ex (over_all fun i =>
      over_slice (A := Unit ⊕ J) (h i) Sum.inl (fun j => .inr ⟨i,j⟩))
    obtain ⟨v,hv⟩ := (f A B (fun j => g j.1 j.2) _ test).mp ⟨Point x,hit⟩
    exact ⟨v,fun i hi => (eq ⟨i,hi⟩ v).mpr (hv _)⟩
  obtain ⟨v,hv⟩ := sat _ (small.union (c.image Prod.snd)) S fo fin
  refine ⟨v (),?_⟩
  intro I _ a b m R hr
  let J := {i // (a i,b i) ∈ G}
  let l := fun i : J => a i.val
  let k := fun i : J => b i.val
  let σ := fun i => if h : (a i,b i) ∈ G then (Sum.inr (⟨i,h⟩ : J) : Unit ⊕ J) else .inl ()
  have pair (i) : (Sum.elim (Point x) l (σ i),Sum.elim v k (σ i)) = (a i,b i) := by
    unfold σ
    split
    · rfl
    next h => exact ((Set.mem_insert_iff.mp (m i)).resolve_right h).symm
  have le : Sum.elim (Point x) l ∘ σ = a := funext fun i => congrArg Prod.fst (pair i)
  have re : Sum.elim v k ∘ σ = b := funext fun i => congrArg Prod.snd (pair i)
  have go (P) (hp : Over D M P) (t : P a) : P b := by
    let T := fun (z : Unit → X) (w : J → X) => P (Sum.elim z w ∘ σ)
    have defn : BinaryOver D M T := by
      have eta (u : Unit ⊕ J → X) : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u :=
        by funext i; cases i <;> rfl
      simpa only [BinaryOver,T,eta] using over_pre hp σ
    have yes : T (Point x) l := by unfold T; rwa [le]
    rw [← re]
    exact hv (fun z => T z k) ⟨J,inferInstance,l,k,T,fun i => i.property,defn,yes,fun _ => Iff.rfl⟩
  exact ⟨go _ hr,fun t => Classical.byContradiction fun bad => go _ (over_not hr) bad t⟩

theorem mapped_apart (el : ElementaryBase D M) (f : TypeMap D M G)
    {a b : X} (g : (a,b) ∈ G) (k : (x,y) ∈ G) (h : ApartAt D M a x) : ApartAt D M b y := by
  apply pair_by_witness el
  intro R hr hit
  have eq := f (AtTwo a x) (AtTwo b y) (by rintro (_|_); exact g; exact k) _ hr
  obtain ⟨u,hu,t⟩ := sample_independent h hr (eq.mpr hit)
  have fixed : Over D M (fun v : Unit → X => R (u ()) (v ())) := over_fix hr id hu
  exact ⟨u (),hu (),(f (Point x) (Point y) (fun _ => k) _ fixed).mp t⟩

theorem joint_type [Finite I] [Finite J] (stable : StableTests D)
    {a b : I → X} {c d : J → X}
    (l : ∀ R, Over D M R → (R a ↔ R b)) (r : ∀ T, Over D M T → (T c ↔ T d))
    (p : IndependentOver D M a c) (q : IndependentOver D M b d)
    {R : (I → X) → (J → X) → Prop} (h : BinaryOver D M R) : R a c ↔ R b d := by
  obtain ⟨P,Q,hp,hq,u⟩ := p
  obtain ⟨A,B,ha,hb,v⟩ := q
  have hd : Traces D M d Q := ⟨hq.1,fun T ht => (r T ht).symm.trans (hq.2 _ ht)⟩
  have hx : Traces D M b P := ⟨hp.1,fun T ht => (l T ht).symm.trans (hp.2 _ ht)⟩
  obtain ⟨n,ban⟩ := stable _ _ R (over_top h)
  calc
    R a c ↔ Mean P (fun x => Mean Q (R x)) := u _ h
    _ ↔ Mean P (fun x => R x d) := product_inner hx hd h
    _ ↔ Mean P (fun x => Mean B (R x)) := (product_inner hx hb h).symm
    _ ↔ Mean B (fun y => Mean P (fun x => R x y)) := limits_commute ban P B
    _ ↔ Mean B (fun y => R b y) := product_inner hb hx (binary_flip h)
    _ ↔ Mean B (fun y => Mean A (fun x => R x y)) := (product_inner hb ha (binary_flip h)).symm
    _ ↔ Mean A (fun x => Mean B (R x)) := (limits_commute ban A B).symm
    _ ↔ R b d := (v _ h).symm

theorem maps_union (stable : StableTests D) (law : Splits D M) (g : TypeMap D M G)
    (h : TypeMap D M H)
    (apart : ∀ z ∈ G, ∀ w ∈ H, ApartAt D M z.1 w.1 ∧ ApartAt D M z.2 w.2) :
    TypeMap D M (G ∪ H) := by
  intro I _ a b m R hr
  let A := {i // (a i,b i) ∈ G}
  let B := {i // (a i,b i) ∉ G}
  let l := fun i : A => a i.val
  let k := fun i : A => b i.val
  let v := fun i : B => a i.val
  let w := fun i : B => b i.val
  have mem (i : B) : (v i,w i) ∈ H := (m i.val).resolve_left i.property
  let σ := fun i => if t : (a i,b i) ∈ G then (Sum.inl (⟨i,t⟩ : A) : A ⊕ B) else .inr ⟨i,t⟩
  let F := fun (x : A → X) (y : B → X) => R (Sum.elim x y ∘ σ)
  have hf : BinaryOver D M F := by
    have eta (u : A ⊕ B → X) : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u :=
      by funext i; cases i <;> rfl
    simpa only [BinaryOver,F,eta] using over_pre hr σ
  have step := joint_type stable (g l k (fun i => i.property)) (h v w mem)
    (law.join _ _ (fun i j => (apart _ i.property _ (mem j)).1))
    (law.join _ _ (fun i j => (apart _ i.property _ (mem j)).2)) hf
  have le : Sum.elim l v ∘ σ = a := by funext i; simp [σ,l,v]; split <;> rfl
  have re : Sum.elim k w ∘ σ = b := by funext i; simp [σ,k,w]; split <;> rfl
  simpa only [F,le,re] using step

end SparseFO
