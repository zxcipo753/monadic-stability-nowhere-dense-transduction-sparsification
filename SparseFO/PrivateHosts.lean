module
public import SparseFO.ChainComposition

@[expose] public section
open Function
open scoped Classical
namespace SparseFO
noncomputable section
variable {X : Type} {K : GraphOrderClass} {O : X → X → Prop} {r n : ℕ}
  {G : ∀ X : Type, (X → X → Prop) → Prop}

def ChainBase (G : ∀ X : Type, (X → X → Prop) → Prop) : GraphOrderClass :=
  fun X E O => G X E ∧ Finite X ∧ Simple E ∧ ∀ i j, ¬ O i j

def PrivateHosts (G : ∀ X : Type, (X → X → Prop) → Prop) := SumFamily (ChainBase G)

def DropComparisons : {P V : Type} → RealFO OrderedLang P V → RealFO GraphLang P V
  | _,_,.eq i j => .eq i j
  | _,_,.atom (false,r) u => .atom r u
  | _,_,.atom (true,i,_) u => .neg (.eq (u i) (u i))
  | _,_,.mark q i => .mark q i
  | _,_,.neg p => .neg (DropComparisons p)
  | _,_,.conj p q => .conj (DropComparisons p) (DropComparisons q)
  | _,_,@RealFO.allOf _ _ _ I _ p => .allOf (fun i : I => DropComparisons (p i))
  | _,_,@RealFO.ex _ _ _ I _ p => .ex (I := I) (DropComparisons p)
  | _,_,.subst g f p => .subst g f (DropComparisons p)

theorem drop_comparisons {P V : Type} (E : X → X → Prop) (o : ∀ i j, ¬ O i j)
    (p : RealFO OrderedLang P V) (M : P → Finset X) (v : V → X) :
    RealSat (AdjacencyData E) (DropComparisons p) M v ↔ RealSat (OrderedData E O) p M v := by
  induction p with
  | eq | mark => exact Iff.rfl
  | atom j f =>
    rcases j with ⟨(_|_),i,l⟩
    · exact Iff.rfl
    exact iff_of_false (fun t => t rfl) (o _ _)
  | neg _ ih => exact not_congr (ih M v)
  | conj _ _ ih jh => exact and_congr (ih M v) (jh M v)
  | allOf _ ih => exact forall_congr' fun i => ih i M v
  | ex _ ih => exact exists_congr fun u => ih M (Sum.elim u v)
  | subst _ _ _ ih => exact ih _ _

theorem chain_base_low (nd : NowhereDense G) : MonadicallyDependent (OrderedClass (ChainBase G)) := by
  apply stable_dependent
  intro P _ p
  obtain ⟨n,h⟩ := graph_singletons nd P (DropComparisons p)
  refine ⟨n,?_⟩
  rintro X _ ⟨E,O,⟨m,_,s,o⟩,rfl⟩ M ⟨x,y,t⟩
  exact h _ _ ⟨E,m,s,rfl⟩ M ⟨x,y,fun i j => (drop_comparisons E o p M _).trans (t i j)⟩

theorem chain_base_hosts (nd : NowhereDense G) : OrderedHosts (ChainBase G) :=
  ⟨fun _ _ _ h => h.2.1,fun _ _ _ h => h.2.2.1,fun _ _ _ h =>
    ⟨fun x => h.2.2.2 x x,fun t => (h.2.2.2 _ _ t).elim,fun t => (h.2.2.2 _ _ t).elim⟩,
    chain_base_low nd⟩

variable (S : ChainSum)

theorem block_point_eq {u v : BlockPoint S} (e : u.1 = v.1) (t : u.2.val = v.2.val) : u = v := by
  rcases u with ⟨x,i⟩; rcases v with ⟨y,j⟩
  change x = y at e; subst y
  exact congrArg (Sigma.mk x) (Fin.ext t)

theorem block_forest (h : ForestOrder S.order) : ForestOrder (BlockLine S) := by
  have lift {x y : BlockPoint S} (e : x.1 = y.1) :
      BlockLine S x y ∨ x = y ∨ BlockLine S y x := by
    rcases lt_trichotomy x.2.val y.2.val with a|a|a
    · exact .inl (.inr ⟨e,a⟩)
    · exact .inr (.inl (block_point_eq S e a))
    exact .inr (.inr (.inr ⟨e.symm,a⟩))
  refine ⟨fun x t => t.elim (h.irrefl _) (fun u => lt_irrefl _ u.2),?_,?_⟩
  · rintro x y z (u|⟨p,q⟩) (v|⟨a,b⟩)
    · exact .inl (h.trans u v)
    · exact .inl (a ▸ u)
    · exact .inl (p.symm ▸ v)
    exact .inr ⟨p.trans a,lt_trans q b⟩
  rintro x y z (u|⟨p,q⟩) (v|⟨a,b⟩)
  · rcases h.chain u v with t|t|t
    · exact .inl (.inl t)
    · exact lift t
    exact .inr (.inr (.inl t))
  · exact .inl (.inl (a.symm ▸ u))
  · exact .inr (.inr (.inl (p.symm ▸ v)))
  exact lift (p.trans a.symm)

theorem block_linear (h : StrictLine S.order) : StrictLine (BlockLine S) := by
  have t := block_forest S ⟨h.1,fun a b => h.2.1 _ _ _ a b,
    fun {x y z} _ _ => by
      by_cases e : x = y
      · exact .inr (.inl e)
      exact (h.2.2 _ _ e).imp id Or.inr⟩
  refine ⟨t.irrefl,fun _ _ _ => t.trans,fun x y ne => ?_⟩
  by_cases e : x.1 = y.1
  · exact (lt_or_gt_of_ne (show x.2.val ≠ y.2.val from fun r => ne (block_point_eq S e r))).imp
      (fun r => .inr ⟨e,r⟩) (fun r => .inr ⟨e.symm,r⟩)
  exact (h.2.2 _ _ e).imp Or.inl Or.inl

theorem sum_hosts (k : OrderedHosts K) : OrderedHosts (SumFamily K) := by
  refine ⟨?_,?_,?_,chain_composition k.joint⟩
  · rintro X E O ⟨S,_,e⟩; cases e; infer_instance
  · rintro X E O ⟨S,m,e⟩
    cases e
    have s := k.simple _ _ _ m
    exact ⟨fun _ t => s.1 _ t.2.2,fun _ _ t => ⟨t.2.1,t.1,s.2 _ _ t.2.2⟩⟩
  rintro X E O ⟨S,m,e⟩
  cases e
  exact block_forest _ (k.order _ _ _ m)

theorem walk_active {A : BlockPoint S → Prop} {x y : BlockPoint S}
    (h : Within (BlockGraph S) A x r y) : x = y ∨ x.2 = 0 ∧ y.2 = 0 := by
  induction r generalizing y with
  | zero => exact .inl h.2
  | succ r ih =>
    rcases h with t|⟨_,z,t,u⟩
    · exact ih t
    exact .inr ⟨(ih t).elim (fun e => e.symm ▸ u.1) And.left,u.2.1⟩

theorem block_minor (h : CliqueMinor (BlockGraph S) r (n+2)) :
    CliqueMinor S.edge r (n+2) := by
  obtain ⟨A,c,cen,dis,w,t⟩ := h
  have active (i) (u) (p : A i u) : u.2 = 0 := by
    obtain ⟨j,ne⟩ := exists_ne i
    obtain ⟨x,y,a,_,b⟩ := t i j ne.symm
    have hc : (c i).2 = 0 := (walk_active S (w _ _ a)).elim (fun e => e.symm ▸ b.1) And.left
    exact (walk_active S (w _ _ p)).elim (fun e => e ▸ hc) And.right
  refine ⟨fun i => PartImage Sigma.fst (A i),Sigma.fst ∘ c,fun i => ⟨_,cen i,rfl⟩,?_,?_,?_⟩
  · rintro i j _ ⟨u,a,rfl⟩ ⟨v,b,e⟩
    have q := block_point_eq S e (by rw [active _ _ b,active _ _ a]; rfl)
    exact dis _ _ u a (q ▸ b)
  · rintro i _ ⟨x,a,rfl⟩
    exact project_walk Sigma.fst (fun _ _ h => .inr h.2.2) (w _ _ a)
  intro i j ne
  obtain ⟨x,y,a,b,g⟩ := t i j ne
  exact ⟨_,_,⟨_,a,rfl⟩,⟨_,b,rfl⟩,g.2.2⟩

theorem sum_sparse (nd : NowhereDense (ForgetOrder K)) :
    NowhereDense (ForgetOrder (SumFamily K)) := by
  intro r
  obtain ⟨n,t⟩ := nd r
  refine ⟨n+2,?_⟩
  rintro X E ⟨O,S,k,e⟩ h
  cases e
  exact t _ _ ⟨_,k⟩ (minor_order (by omega) (block_minor S h))

theorem private_hosts (nd : NowhereDense G) :
    OrderedHosts (PrivateHosts G) ∧ NowhereDense (ForgetOrder (PrivateHosts G)) := by
  refine ⟨sum_hosts (chain_base_hosts nd),sum_sparse ?_⟩
  intro r
  obtain ⟨n,h⟩ := nd r
  exact ⟨n,by rintro X E ⟨O,m,_⟩; exact h X E m⟩

end
end SparseFO
