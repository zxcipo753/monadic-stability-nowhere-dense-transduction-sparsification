module
public import SparseFO.PoolGrowth

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable (G : RawLayer D n I)

def Taken (o : Ω) := G.slot o '' {v | G.live o v}

variable [Fintype I]

def PoolLayer : Layer D (AddPool G) I where
  inc o := MakeRoom n (Taken G o)
  inj _ := room_inj _ _
  live := G.live
  put o v := FreshSlot n (G.slot o v)
  cover o y := by
    rcases room_cover n (Taken G o) y with a|⟨z,⟨v,h,rfl⟩,e⟩
    · exact Or.inl a
    exact Or.inr ⟨_,h,e⟩
  disj _ v h := room_away ⟨v,h,rfl⟩
  dom := G.dom
  ker := ft_congr G.ker (fun o v => by simp [FreshSlot])

theorem pool_inc (o : Ω) {x : UniverseAt (X o)} (h : LevelAt x ≤ n) :
    (PoolLayer G).inc o x = x := room_fix _ h

theorem pool_rule (o : Ω) (a : I → UniverseAt (X o)) (x : UniverseAt (X o)) :
    LayerGraph (PoolLayer G) o a x ↔ G.live o a ∧ FreshSlot n (G.slot o a) = x := by
  have fix (v) (h : G.live o v) : (PoolLayer G).inc o ∘ v = v :=
    funext fun i => pool_inc G o (G.small o _ h i)
  constructor
  · rintro ⟨v,h,rfl,e⟩
    rw [fix v h]
    exact ⟨h,e⟩
  exact fun t => ⟨_,t.1,fix _ t.1,t.2⟩

theorem pool_focus_eq (d : Ready D n) (o : Ω) (k r) (a) :
    D o k r ((PoolLayer G).inc o ∘ a) ↔ D o k r a := by
  obtain ⟨_,_,f,p,e,t,_⟩ := d.focus k r
  dsimp only at e
  rw [e,e]
  constructor
  · intro h
    have eq : (PoolLayer G).inc o ∘ a ∘ f = a ∘ f :=
      funext fun i => pool_inc G o ((room_level n (Taken G o) (a (f i))) ▸ t _ _ h i)
    exact (congrArg (Interp (D o) p) eq) ▸ h
  intro h
  have eq : (PoolLayer G).inc o ∘ a ∘ f = a ∘ f := funext fun i => pool_inc G o (t _ _ h i)
  rwa [comp_assoc,eq]

theorem pool_inc_atom (d : Ready D n) (o : Ω) (k r) (a) :
    AddPool G o k r ((PoolLayer G).inc o ∘ a) ↔ D o k r a := by
  by_cases z : KeyOf r = some n
  · refine iff_of_false ?_ (d.vacant k r n z le_rfl o a)
    rcases r with r|r|⟨i,l,f⟩ <;> try contradiction
    obtain rfl : i = n := Option.some.inj z
    simp only [AddPool]
    split
    · split
      · rintro ⟨h,e⟩
        exact (PoolLayer G).disj o _ h _ e
      exact id
    contradiction
  exact (pool_old G r z _ _).trans (pool_focus_eq G d o _ _ _)

theorem pool_new_test :
    FamilyTest (AddPool G) (fun o v => LayerGraph (PoolLayer G) o (v ∘ Sum.inl) (v (.inr ()))) :=
  ⟨PoolGraph L n I,fun o v => (pool_graph G o v).trans (pool_rule _ _ _ _).symm⟩

theorem pool_old_test :
    FamilyTest (AddPool G) (fun o v => OnOld (PoolLayer G) o (v ())) := by
  apply ft_congr (ft_not (ft_ex (pool_new_test G)))
  intro o v
  constructor
  · intro b
    rcases (PoolLayer G).cover o (v ()) with g|⟨a,d,e⟩
    · exact g
    exact (b ⟨(PoolLayer G).inc o ∘ a,a,d,rfl,e⟩).elim
  rintro ⟨w,hw⟩ ⟨_,a,d,_,e⟩
  exact (PoolLayer G).disj o a d w (e.trans hw.symm)

theorem pool_language (d : Ready D n) : LayerLanguage (PoolLayer G) := by
  refine ⟨?_,pool_new_test G,?_⟩
  · intro k r
    have t := ft_all (F := fun i o (v : Fin k → _) => OnOld (PoolLayer G) o (v i))
      fun i => ft_pre (pool_old_test G) (fun _ => i)
    apply ft_congr (ft_and t (ft_test (AddPool G) (.atom r id)))
    intro o v
    rw [old_points]
    constructor
    · rintro ⟨⟨a,rfl⟩,h⟩
      exact ⟨_,rfl,(pool_inc_atom G d o k r a).mp h⟩
    rintro ⟨a,rfl,h⟩
    exact ⟨⟨_,rfl⟩,(pool_inc_atom G d o k r a).mpr h⟩
  intro k r
  by_cases z : KeyOf r = some n
  · rcases r with r|r|⟨i,l,f⟩ <;> try contradiction
    obtain rfl : i = n := Option.some.inj z
    by_cases sz : Fintype.card I = l
    · subst l
      let g := f ∘ Sum.map (Fintype.equivFin I) id
      apply ft_congr (layer_new_atom (PoolLayer G) (g ∘ Sum.inl) (g (.inr ())))
      intro o v
      rw [pool_rule]
      simp [AddPool,RawGraph,g,Decoded]
      rfl
    apply ft_congr (ft_const D False)
    intros; simp [AddPool,sz]
  obtain ⟨B,h,f,p,e,t,_⟩ := d.focus k r
  apply ft_congr (ft_pre (layer_old_atom (PoolLayer G) (ft_test D p)) (Prod.map f id))
  intro o v
  dsimp only at e
  rw [pool_old G r z,e]
  let a := Decoded (LayerValue (PoolLayer G) o) v ∘ f
  change OldTest (PoolLayer G) (fun o => Interp (D o) p) o a ↔ Interp (D o) p a
  constructor
  · rintro ⟨b,u,y⟩
    have eq := funext fun i => pool_inc G o (t o b y i)
    exact (show b = a from eq.symm.trans u) ▸ y
  exact fun y => ⟨_,funext fun i => pool_inc G o (t o a y i),y⟩

end
end SparseFO
