module
public import SparseFO.CopyMatrices

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable (O : ∀ o, X o → X o → Prop)

def OnGround {W : Type} (R : W → W → Prop) (x y : UniverseAt W) :=
  ∃ a b, x = .inl a ∧ y = .inl b ∧ R a b

theorem ground_order {W : Type} {R : W → W → Prop} (ord : ForestOrder R) :
    ForestOrder (OnGround R) := by
  constructor
  · rintro _ ⟨a,b,rfl,e,t⟩
    cases e
    exact ord.irrefl _ t
  · rintro _ _ _ ⟨a,b,rfl,rfl,t⟩ ⟨c,d,e,rfl,h⟩
    cases e
    exact ⟨_,_,rfl,rfl,ord.trans t h⟩
  rintro _ _ _ ⟨a,b,rfl,rfl,t⟩ ⟨c,d,rfl,e,h⟩
  cases e
  rcases ord.chain t h with l|l|l
  · exact .inl ⟨_,_,rfl,rfl,l⟩
  · exact .inr (.inl (congrArg _ l))
  exact .inr (.inr ⟨_,_,rfl,rfl,l⟩)

theorem ground_comparison (D : PoolData L X) (o : Ω) (x y) :
    JointPool O D o 2 (.inl (.inr (0,1))) (Fin.cases x (fun _ => y)) ↔ OnGround (O o) x y := by
  constructor
  · rintro ⟨a,e,t⟩
    exact ⟨a 0,a 1,(congrFun e 0).symm,(congrFun e 1).symm,t⟩
  rintro ⟨a,b,rfl,rfl,h⟩
  refine ⟨(Fin.cases a (fun _ => b) : Fin 2 → X o),?_,?_⟩
  · funext i; cases i using Fin.cases <;> rfl
  exact h

abbrev GroundWires (O : ∀ o, X o → X o → Prop) {D : PoolData L X}
    {s : InputPanel D} (i : IndexTag s) (o : Ω) :=
  LineData (WireData (TaggedFacts s (D o)).binary) (OnNamed i (OnGround (O o)))

def NamesToWires {s : InputPanel D} (i : IndexTag s) : CopyScheme (PoolLang (LineLang L))
    (LineLang (WireLang (StoredEdge s))) Empty (Fintype.card ↥s.1) where
  domain l := RenameRel OrderSlot (LabelAt s.1 l).val
  rel n r t := match r with
    | .inl (.edge b) => .subst id (AtTwo 0 1) (RenameRel OrderSlot (StoredFormula s b))
    | .inr (a,b) => if t a = i ∧ t b = i then
        .atom (k := 2) (.inl (.inr (0,1))) (Fin.cases a (fun _ => b)) else .neg (.eq a a)

theorem names_to_wires {s : InputPanel D} (i : IndexTag s) (o : Ω) :
    ReadsCopy (NamesToWires i) (JointPool O D o) Empty.elim Subtype.val (GroundWires O i o) := by
  refine ⟨Subtype.val_injective,?_,?_⟩
  · intro l x
    refine (rename_rel (joint_slot O D o) (LabelAt s.1 l).val Empty.elim (Point x)).trans ?_
    exact ⟨fun h => ⟨⟨(l,x),h⟩,rfl⟩,by rintro ⟨⟨_,t⟩,e⟩; cases e; exact t⟩
  rintro n (r|⟨a,b⟩) v
  · cases r with
    | edge r =>
      have e : (Prod.snd ∘ Subtype.val ∘ v) ∘ AtTwo 0 1 =
          AtTwo (ForgetName (v 0)) (ForgetName (v 1)) := by funext t; cases t <;> rfl
      simp only [NamesToWires,RealSat,comp_id,e]
      exact rename_rel (joint_slot O D o) (StoredFormula s r) _ _
  change RealSat _ (if (v a).val.1 = i ∧ (v b).val.1 = i then _ else _) _ _ ↔
    OnNamed i (OnGround (O o)) (v a) (v b)
  split
  · rename_i h
    have e : (Prod.snd ∘ Subtype.val ∘ v) ∘ Fin.cases a (fun _ : Fin 1 => b) =
        Fin.cases (ForgetName (v a)) (fun _ : Fin 1 => ForgetName (v b)) := by
      funext z; cases z using Fin.cases <;> rfl
    rw [RealSat,e,ground_comparison]
    exact ⟨fun t => ⟨h.1,h.2,t⟩,fun t => t.2.2⟩
  rename_i h
  exact iff_of_false (fun t => t rfl) (fun t => h ⟨t.1,t.2.1⟩)

end
end SparseFO
