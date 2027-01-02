module
public import SparseFO.SupplyEntries

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable {s : BuiltPanel D} {A : ∀ o, StructureOn L (X o)}
    {c : PanelCodes s} {P : SortBook L (IndexTag s) (PadWidth c)}

variable {h : BookFit A c P} {i l r : IndexTag s} {a b q : Bare (PoolLang L) TwoRoles}

def JoinedPair (a b : Bare (PoolLang L) TwoRoles) : Bare (PoolLang L) (TwoRoles ⊕ Unit) :=
  .conj (.subst id (AtTwo (.inr ()) (.inl (.inl ()))) a)
    (.subst id (AtTwo (.inr ()) (.inl (.inr ()))) b)

theorem joined_pair (o : Ω) (v x) : RuleGraph (D o) (JoinedPair a b) v x ↔
    Interp (D o) a (AtTwo x (v (.inl ()))) ∧ Interp (D o) b (AtTwo x (v (.inr ()))) := by
  have e (j : TwoRoles) : Sum.elim v (Point x) ∘ AtTwo (.inr ()) (.inl j) = AtTwo x (v j) :=
    by funext z; cases z <;> rfl
  simp only [RuleGraph,Interp,JoinedPair,RealSat,comp_id,e]

theorem pair_supply {p u v : TagName L} (law : ∀ o, PairImage (D o) a b p q)
    (ty : ∀ o x y, Interp (D o) q (AtTwo x y) → InsideTag (D o) u x ∧ InsideTag (D o) v y) :
    TableSupply D p (Sum.elim (fun _ => u) (fun _ => v)) (JoinedPair a b) := by
  intro o z e
  obtain ⟨x,y,k⟩ := (law o).onto _ e
  have t := ty _ _ _ ((law o).typed _ _ _ k.1 k.2).2
  refine ⟨AtTwo x y,?_,(joined_pair _ _ _).mpr k⟩
  rintro (_|_)
  · exact t.1
  exact t.2

variable {f : PadTable c (TwoRoles ⊕ Unit)}
    (g : SupplyRule h i (AtTwo l r) (JoinedPair a b) f)

theorem pair_supply_test (g : SupplyRule h i (AtTwo l r) (JoinedPair a b) f) (o v)
    (t : (QLift P f).run (A o) v) :
    ((∀ k, (v (.inl k)).1 = AtTwo l r k) ∧ (v (.inr ())).1 = i) ∧
    Interp (D o) a (AtTwo (NodeAt h o (v (.inr ()))) (NodeAt h o (v (.inl (.inl ()))))) ∧
    Interp (D o) b (AtTwo (NodeAt h o (v (.inr ()))) (NodeAt h o (v (.inl (.inr ()))))) := by
  have step : Feeds (QLift P f) (A o) (v ∘ Sum.inl) (v (.inr ())) := by
    unfold Feeds
    rwa [show Sum.elim (v ∘ Sum.inl) (Point (v (.inr ()))) = v by funext k; cases k <;> rfl]
  obtain ⟨x,y,z⟩ := (supply_graph g o _ _).mp step
  exact ⟨⟨x,y⟩,(joined_pair _ _ _).mp z⟩

include g
theorem pair_keys (o : Ω) (law : PairImage (D o) a b (LabelAt s.1 i).val q) :
    DeterminesAt (QLift P f) Sum.inl (.inr ()) (A o) ∧
    ∀ j, DeterminesAt (QLift P f) Sum.inr (.inl j) (A o) := by
  constructor
  · intro v w e d same
    obtain ⟨⟨_,m⟩,u,t⟩ := pair_supply_test g _ _ e
    obtain ⟨⟨_,n⟩,z,k⟩ := pair_supply_test g _ _ d
    rw [same] at u t
    obtain ⟨x,_,one⟩ := law.total _ _ (law.typed _ _ _ z k).2
    exact node_eq h (m.trans n.symm) ((one _ ⟨u,t⟩).trans (one _ ⟨z,k⟩).symm)
  intro j v w e d same
  obtain ⟨⟨m,_⟩,u,t⟩ := pair_supply_test g _ _ e
  obtain ⟨⟨n,_⟩,z,k⟩ := pair_supply_test g _ _ d
  rw [same] at u t
  apply node_eq h ((m _).trans (n _).symm)
  cases j
  · exact law.left _ _ _ u z
  exact law.right _ _ _ t k

theorem pair_grid (o : Ω) (law : PairImage (D o) a b (LabelAt s.1 i).val q)
    (ban : ¬ RectangleOf (fun x y => Interp (D o) q (AtTwo x y)) m) :
    ¬ RectangleOf (QBinary (QPairDomain (QLift P f)) (A o)) (m+1) := by
  rintro ⟨x,y,ix,iy,e⟩
  have facts (j k) : (x j).1 = l ∧ (y k).1 = r ∧
      Interp (D o) q (AtTwo (NodeAt h o (x j)) (NodeAt h o (y k))) := by
    obtain ⟨z,t⟩ := (q_pair_domain _ _ _ _).mp (e j k)
    obtain ⟨u,_,v⟩ := (supply_graph g _ _ _).mp t
    obtain ⟨b,c⟩ := (joined_pair _ _ _).mp v
    exact ⟨u (.inl ()),u (.inr ()),(law.typed _ _ _ b c).2⟩
  apply ban
  refine ⟨fun j => NodeAt h o (x j.castSucc),fun j => NodeAt h o (y j.castSucc),?_,?_,
    fun _ _ => (facts _ _).2.2⟩
  · exact fun j k e => Fin.castSucc_injective _ (ix (node_eq h
      ((facts _ 0).1.trans (facts _ 0).1.symm) e))
  exact fun j k e => Fin.castSucc_injective _ (iy (node_eq h
    ((facts 0 _).2.1.trans (facts 0 _).2.1.symm) e))

end
end SparseFO
