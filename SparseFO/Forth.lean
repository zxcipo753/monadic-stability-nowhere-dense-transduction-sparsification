module
public import SparseFO.Views

@[expose] public section
open Filter Finset
open scoped Classical
namespace SparseFO

variable {L T : ℕ → Type} {A B : Expansion L T} {G : Set (A.space × B.space)}

def Requested (A B : Expansion L T) (G : Set (A.space × B.space)) (x : A.space) :=
  {R : (Unit → B.space) → Prop | ∃ (I : Type) (_ : Finite I) (a : I → A.space)
    (b : I → B.space) (p : Bare T (Unit ⊕ I)), (∀ i, (a i,b i) ∈ G) ∧
    Expressed A p (Sum.elim (Point x) a) ∧
    ∀ v, R v ↔ InBase (PublicSet B) v ∧ Expressed B p (Sum.elim v b)}

theorem requests_over {x : A.space} {R} (h : R ∈ Requested A B G x) :
    Over B.full (Prod.snd '' G) R := by
  obtain ⟨I,_,a,b,p,g,_,e⟩ := h
  have v : Over B.full (Prod.snd '' G) (InBase (PublicSet B) (I := Unit)) := by
    apply over_all
    intro i
    exact ⟨Empty,inferInstance,.subst id (fun _ => i) B.view.dom,
      Empty.elim,fun j => j.elim,fun _ => Iff.rfl⟩
  have f : Over B.full (Prod.snd '' G) (Expressed B p) :=
    ⟨Empty,inferInstance,_,Empty.elim,fun j => j.elim,fun _ => Iff.rfl⟩
  have par : InBase (Prod.snd '' G) b := fun i => ⟨_,g i,rfl⟩
  apply over_congr (over_and v (over_fix f Sum.swap par))
  intro u
  have eq : Sum.elim b u ∘ Sum.swap = Sum.elim u b := by funext i; cases i <;> rfl
  rw [eq,e]

theorem finite_requests (h : TraceGraph A B G) {x : A.space} (hx : x ∈ PublicSet A)
    (s : Finset ↥(Requested A B G x)) : ∃ v, ∀ i ∈ s, i.val v := by
  have all := fun i : ↥s => i.val.property
  change ∀ i : ↥s, ∃ (I : Type) (_ : Finite I) (a : I → A.space)
    (b : I → B.space) (p : Bare T (Unit ⊕ I)), (∀ j, (a j,b j) ∈ G) ∧
    Expressed A p (Sum.elim (Point x) a) ∧
    ∀ v, i.val.val v ↔ InBase (PublicSet B) v ∧ Expressed B p (Sum.elim v b) at all
  choose I c a b p g t e using all
  let _ : ∀ i, Finite (I i) := c
  let J := Σ i, I i
  let l := fun j : J => a j.1 j.2
  let r := fun j : J => b j.1 j.2
  let f := fun i => Sum.map (id : Unit → Unit) (Sigma.mk i : I i → J)
  let q : Bare T (Unit ⊕ J) := .allOf fun i : ↥s => .subst id (f i) (p i)
  have hq (C : Expansion L T) (u : Unit → C.space) (w : J → C.space) :
      Expressed C q (Sum.elim u w) ↔ ∀ i, Expressed C (p i) (Sum.elim u (w ∘ Sigma.mk i)) := by
    simp only [q,Expressed,Interp,Relative,RealSat,Function.comp_id]
    apply forall_congr'
    intro i
    have eq : Sum.elim u w ∘ f i = Sum.elim u (w ∘ Sigma.mk i) := by
      funext j; cases j <;> rfl
    rw [eq]
  have tr := h.2 _ (.ex q) l r (fun j => g j.1 j.2)
  obtain ⟨v,hv,hit⟩ := (visible_ex B q r).mp
    (tr.mp ((visible_ex A q l).mpr ⟨Point x,fun _ => hx,(hq A _ _).mpr t⟩))
  exact ⟨v,fun i hi => (e ⟨i,hi⟩ v).mpr ⟨hv,(hq B v r).mp hit ⟨i,hi⟩⟩⟩

theorem match_one (sat : Saturated B.full) (h : Narrow A B G)
    {x : A.space} (hx : x ∈ PublicSet A) :
    ∃ y, Narrow A B (insert (x,y) G) := by
  obtain ⟨v,hv⟩ := sat _ (h.1.image Prod.snd) _ (fun _ t => requests_over t)
    (finite_requests h.2 hx)
  have pass {I : Type} [Finite I] (a : I → A.space) (b : I → B.space)
      (g : ∀ i, (a i,b i) ∈ G) (p : Bare T (Unit ⊕ I))
      (t : Expressed A p (Sum.elim (Point x) a)) :
      InBase (PublicSet B) v ∧ Expressed B p (Sum.elim v b) :=
    hv (fun w => InBase (PublicSet B) w ∧ Expressed B p (Sum.elim w b))
      ⟨I,inferInstance,a,b,p,g,t,fun _ => Iff.rfl⟩
  have vis := (pass (I := Empty) Empty.elim Empty.elim (fun i => i.elim)
    (.eq (.inl ()) (.inl ())) (by simp [Expressed,Interp,Relative,RealSat])).1
  refine ⟨v (),h.1.insert _,?_,?_⟩
  · rintro z (rfl|t)
    · exact ⟨hx,vis ()⟩
    exact h.2.1 z t
  intro I _ p a b r
  let J := {i : I // (a i,b i) ∈ G}
  let f (i : I) : Unit ⊕ J := if t : (a i,b i) ∈ G then .inr ⟨i,t⟩ else .inl ()
  let l := fun j : J => a j.val
  let u := fun j : J => b j.val
  have eq (i) : (Sum.elim (Point x) l (f i),Sum.elim v u (f i)) = (a i,b i) := by
    unfold f
    split
    · rfl
    next t => exact ((Set.mem_insert_iff.mp (r i)).resolve_right t).symm
  have left : Sum.elim (Point x) l ∘ f = a := funext fun i => congrArg Prod.fst (eq i)
  have right : Sum.elim v u ∘ f = b := funext fun i => congrArg Prod.snd (eq i)
  have yes (q : Bare T I) (t : Expressed A q a) : Expressed B q b := by
    have ok := pass l u (fun i => i.property) (.subst id f q)
      ((visible_sub _ _ _ _).mpr (left.symm ▸ t))
    exact right ▸ (visible_sub _ _ _ _).mp ok.2
  refine ⟨yes p,fun t => ?_⟩
  by_contra no
  have v := yes (.neg p) (by simpa only [Expressed,Interp,Relative,RealSat] using no)
  exact (show ¬ Expressed B p b by simpa only [Expressed,Interp,Relative,RealSat] using v) t


theorem grow_domain (sat : Saturated B.full) (h : Narrow A B G)
    {S : Set A.space} (c : S.Countable) :
    ∃ H, Narrow A B H ∧ G ⊆ H ∧ ∀ x ∈ S, x ∈ PublicSet A → ∃ y, (x,y) ∈ H := by
  let _ : Countable ↥S := c
  obtain ⟨code,inj⟩ := Countable.exists_injective_nat ↥S
  let Node := {R // Narrow A B R}
  have step (n : ℕ) (u : Node) : ∃ v : Node, u.val ⊆ v.val ∧
      ∀ x : ↥S, code x = n → x.val ∈ PublicSet A → ∃ y, (x.val,y) ∈ v.val := by
    by_cases ex : ∃ x : ↥S, code x = n ∧ x.val ∈ PublicSet A
    · obtain ⟨x,rfl,vis⟩ := ex
      obtain ⟨y,t⟩ := match_one sat u.property vis
      refine ⟨⟨_,t⟩,Set.subset_insert _ _,fun z e _ => ?_⟩
      have := inj e
      subst z
      exact ⟨y,Set.mem_insert _ _⟩
    exact ⟨u,Set.Subset.refl _,fun x e p => (ex ⟨x,e,p⟩).elim⟩
  choose next sub covers using step
  let s := fun n => Nat.rec (motive := fun _ => Node) ⟨G,h⟩ next n
  let seq := fun n => (s n).val
  have inc : Monotone seq := monotone_nat_of_le_succ fun n => sub n (s n)
  refine ⟨_,graph_union inc (fun n => (s n).property),fun z t => Set.mem_iUnion.mpr ⟨0,t⟩,?_⟩
  intro x hx vis
  let n := code ⟨x,hx⟩
  obtain ⟨y,g⟩ := covers n (s n) ⟨x,hx⟩ rfl vis
  exact ⟨y,Set.mem_iUnion.mpr ⟨n+1,g⟩⟩

theorem both_ways (a : Saturated A.full) (b : Saturated B.full) (h : Narrow A B G)
    {S : Set A.space} {R : Set B.space} (c : S.Countable) (d : R.Countable) :
    ∃ H, Narrow A B H ∧ G ⊆ H ∧
      (∀ x ∈ S, x ∈ PublicSet A → ∃ y, (x,y) ∈ H) ∧
      ∀ y ∈ R, y ∈ PublicSet B → ∃ x, (x,y) ∈ H := by
  obtain ⟨H,hH,i,f⟩ := grow_domain b h c
  obtain ⟨J,hJ,j,g⟩ := grow_domain a (reverse_graph hH) d
  have sub : H ⊆ Rev J := fun z t => rev_test.mpr (j (rev_test.mpr t))
  refine ⟨_,reverse_graph hJ,i.trans sub,?_,?_⟩
  · intro x u v
    obtain ⟨y,t⟩ := f x u v
    exact ⟨y,sub t⟩
  intro y u v
  obtain ⟨x,t⟩ := g y u v
  exact ⟨x,rev_test.mpr t⟩

def VisiblePart (A : Expansion L T) (S : Set A.space) := S ∩ PublicSet A

def Identifies (A B : Expansion L T) (S : Set A.space) (R : Set B.space)
    (G : Set (A.space × B.space)) :=
  ∃ e : ↥(VisiblePart A S) ≃ ↥(VisiblePart B R),
    (∀ z ∈ G, ∃ x, x.val = z.1 ∧ (e x).val = z.2) ∧
    ∀ (I : Type) [Finite I] (p : Bare T I) (a : I → ↥(VisiblePart A S)),
      Expressed A p (Subtype.val ∘ a) ↔ Expressed B p (Subtype.val ∘ e ∘ a)

theorem realize_graph {S : Set A.space} {R : Set B.space} (h : TraceGraph A B G)
    (inside : ∀ z ∈ G, z.1 ∈ S ∧ z.2 ∈ R)
    (f : ∀ x ∈ S, x ∈ PublicSet A → ∃ y, (x,y) ∈ G)
    (g : ∀ y ∈ R, y ∈ PublicSet B → ∃ x, (x,y) ∈ G) :
    Identifies A B S R G := by
  have each (x : ↥(VisiblePart A S)) : ∃ y : ↥(VisiblePart B R), (x.val,y.val) ∈ G := by
    obtain ⟨y,t⟩ := f _ x.property.1 x.property.2
    exact ⟨⟨y,(inside _ t).2,(h.1 _ t).2⟩,t⟩
  choose e he using each
  have bij : Function.Bijective e := by
    constructor
    · intro x z eq
      exact Subtype.ext ((graph_eq h (he x) (he z)).mpr (congrArg Subtype.val eq))
    intro y
    obtain ⟨x,t⟩ := g _ y.property.1 y.property.2
    let u : ↥(VisiblePart A S) := ⟨x,(inside _ t).1,(h.1 _ t).1⟩
    exact ⟨u,Subtype.ext ((graph_eq h (he u) t).mp rfl)⟩
  refine ⟨Equiv.ofBijective e bij,?_,fun I _ p a => h.2 _ p _ _ (fun i => he (a i))⟩
  intro z t
  let x : ↥(VisiblePart A S) := ⟨z.1,(inside _ t).1,(h.1 _ t).1⟩
  exact ⟨x,rfl,(graph_eq h (he x) t).mp rfl⟩


end SparseFO
