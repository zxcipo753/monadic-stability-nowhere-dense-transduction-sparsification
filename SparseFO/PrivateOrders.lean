module
public import SparseFO.HalfGraphReaders

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

abbrev OrderFamily := ∀ X : Type, (X → X → Prop) → Prop
abbrev BaseFamily := ∀ X : Type, (X → X → Prop) → Prop

def EmbedOrder {X Y : Type} (O : X → X → Prop) (R : Y → Y → Prop) :=
  ∃ f : X → Y, Injective f ∧ ∀ i j, O i j ↔ R (f i) (f j)

def HereditaryOrder (T : OrderFamily) := ∀ X Y O R, T Y R → @EmbedOrder X Y O R → T X O
def Tall (T : OrderFamily) :=
  ∀ n, ∃ X O, T X O ∧ EmbedOrder (fun i j : Fin n => i < j) O
def ParallelChains (w h : ℕ) (x y : Fin w × Fin h) := x.1 = y.1 ∧ x.2 < y.2
def AllParallel (T : OrderFamily) := ∀ w h, T _ (ParallelChains w h)

def TreeCover {L : ℕ → Type} (T : OrderFamily) (H : Structures L) :=
  ∃ K, OrderedHosts K ∧ NowhereDense (ForgetOrder K) ∧ (∀ X E O, K X E O → T X O) ∧ ViaOrdered K H

def PrivateRelations (G : BaseFamily) : Structures PrivateLang := fun X D =>
  ∃ S : ChainSum, G S.base S.edge ∧ Simple S.edge ∧ (∀ x, 0 < S.len x) ∧
    (⟨X,D⟩ : Σ Y, StructureOn PrivateLang Y) = ⟨BlockPoint S,PrivateData S⟩

def PrivateGraphs (G : BaseFamily) : Structures EdgeOnly := fun X D =>
  ∃ S : ChainSum, G S.base S.edge ∧ Simple S.edge ∧ (∀ x, 0 < S.len x) ∧
    (⟨X,D⟩ : Σ Y, StructureOn EdgeOnly Y) = ⟨SidePoint S,SingleEdge (PrivateEdge S)⟩

def SupportsBase (G : BaseFamily) (K : GraphOrderClass) :=
  ∀ (X : Type) [Finite X] (E : X → X → Prop), G X E → Simple E → ∃ O, K X E O

variable {G : BaseFamily} {K : GraphOrderClass} {T : OrderFamily} {L : ℕ → Type}

theorem private_readers (k : OrderedHosts K) (m : SupportsBase G K) :
    ViaOrdered (SumFamily K) (PrivateRelations G) ∧ ViaOrdered (SumFamily K) (PrivateGraphs G) := by
  constructor
  · refine ⟨1,Nat.one_pos,Unit,inferInstance,PrivateDecoder,?_⟩
    rintro Y D ⟨S,t,s,_,e⟩
    cases e
    obtain ⟨O,o⟩ := m S.base S.edge t s
    let A := {S with order := O}
    have eq : PrivateData S = PrivateData A := by funext n j v; cases j <;> rfl
    rw [eq]
    exact ⟨_,_,_,⟨A,o,rfl⟩,private_output A (k.order _ _ _ o)⟩
  refine ⟨2,by decide,Unit,inferInstance,GraphPrivateDecoder,?_⟩
  rintro Y D ⟨S,t,s,_,e⟩
  cases e
  obtain ⟨O,o⟩ := m S.base S.edge t s
  let A := {S with order := O}
  exact ⟨_,_,_,⟨A,o,rfl⟩,private_graph_output A (k.order _ _ _ o)⟩

theorem via_dependent {H : Structures L} (k : OrderedHosts K) (t : ViaOrdered K H) :
    MonadicallyDependent H := by
  obtain ⟨c,p,P,_,T,w⟩ := t
  let S : CopyScheme OrderedLang L P c := ⟨T.domain,T.rel⟩
  apply copy_dependent (T := S) p k.joint
  · rintro X _ ⟨E,O,m,rfl⟩
    exact k.finite _ _ _ m
  intro Y D g
  obtain ⟨X,E,O,h,M,e,inj,d,r⟩ := w Y D g
  exact ⟨_,_,⟨E,O,h,rfl⟩,M,e,inj,d,r⟩

theorem plain_support (G : BaseFamily) : SupportsBase G (ChainBase G) :=
  fun _ _ _ t s => ⟨fun _ _ => False,t,inferInstance,s,fun _ _ => id⟩

theorem private_dependence (nd : NowhereDense G) :
    MonadicallyDependent (PrivateRelations G) ∧ MonadicallyDependent (PrivateGraphs G) := by
  obtain ⟨r,g⟩ := private_readers (chain_base_hosts nd) (plain_support G)
  exact ⟨via_dependent (private_hosts nd).1 r,via_dependent (private_hosts nd).1 g⟩

theorem parallel_order (her : HereditaryOrder T) (t : AllParallel T)
    (S : ChainSum) (h : ∀ x y, ¬ S.order x y) : T _ (BlockLine S) := by
  let _ := Fintype.ofFinite S.base
  let f := Fintype.equivFin S.base
  let l := univ.sup S.len + 1
  let g : BlockPoint S → Fin (Fintype.card S.base) × Fin l := fun x =>
    (f x.1,Fin.castLE (Nat.succ_le_succ (le_sup (f := S.len) (mem_univ _))) x.2)
  refine her _ _ _ _ (t _ l) ⟨g,?_,?_⟩
  · intro x y e
    exact block_point_eq _ (f.injective (congrArg Prod.fst e))
      (congrArg (fun z : _ × Fin l => z.2.val) e)
  intro x y
  exact (or_iff_right (h _ _)).trans (and_congr f.injective.eq_iff.symm Iff.rfl)

theorem tall_order (her : HereditaryOrder T) (t : Tall T) {X : Type} [Finite X]
    {O : X → X → Prop} (h : StrictLine O) : T X O := by
  let _ := Fintype.ofFinite X
  let earlier := fun x => univ.filter (fun y => O y x)
  let f : X → Fin (Fintype.card X + 1) := fun x =>
    ⟨(earlier x).card,Nat.lt_succ_of_le (card_le_univ _)⟩
  have inc (i j) (p : O i j) : f i < f j := by
    apply card_lt_card
    refine ⟨fun y a => mem_filter.mpr ⟨mem_univ _,h.2.1 _ _ _ (mem_filter.mp a).2 p⟩,?_⟩
    exact fun sub => h.1 _ (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,p⟩))).2
  have inj : Injective f := by
    intro i j e
    by_contra a
    exact (h.2.2 _ _ a).elim (fun p => (inc _ _ p).ne e) (fun p => (inc _ _ p).ne e.symm)
  obtain ⟨Y,R,u,g,b,w⟩ := t (Fintype.card X+1)
  refine her _ _ _ _ u ⟨g ∘ f,b.comp inj,fun i j =>
    Iff.trans ?_ (w _ _ )⟩
  exact ⟨inc _ _,fun a => (h.2.2 i j (fun e => a.ne (congrArg f e))).resolve_right
    fun p => (inc _ _ p).not_ge a.le⟩

theorem parallel_covers (nd : NowhereDense G) (her : HereditaryOrder T) (t : AllParallel T) :
    TreeCover T (PrivateRelations G) ∧ TreeCover T (PrivateGraphs G) := by
  have good : ∀ X E O, PrivateHosts G X E O → T X O := by
    rintro X E O ⟨S,m,e⟩; cases e
    exact parallel_order her t S m.2.2.2
  obtain ⟨k,s⟩ := private_hosts nd
  obtain ⟨a,b⟩ := private_readers (chain_base_hosts nd) (plain_support G)
  exact ⟨⟨_,k,s,good,a⟩,⟨_,k,s,good,b⟩⟩

def OrderedBase (G : BaseFamily) :=
  ∃ K : GraphOrderClass, OrderedHosts K ∧ SupportsBase G K ∧
    ∀ X E O, K X E O → G X E ∧ StrictLine O

theorem concatenated_covers (nd : NowhereDense G) (her : HereditaryOrder T) (t : Tall T)
    (ordered : OrderedBase G) :
    TreeCover T (PrivateRelations G) ∧ TreeCover T (PrivateGraphs G) := by
  obtain ⟨K,k,m,u⟩ := ordered
  have good : ∀ X E O, SumFamily K X E O → T X O := by
    rintro X E O ⟨S,p,e⟩; cases e
    exact tall_order her t (block_linear S (u _ _ _ p).2)
  have s : NowhereDense (ForgetOrder K) := by
    intro r
    obtain ⟨n,h⟩ := nd r
    exact ⟨n,by rintro X E ⟨O,p⟩; exact h X E (u _ _ _ p).1⟩
  obtain ⟨a,b⟩ := private_readers k m
  exact ⟨⟨_,sum_hosts k,sum_sparse s,good,a⟩,⟨_,sum_hosts k,sum_sparse s,good,b⟩⟩

end
end SparseFO
