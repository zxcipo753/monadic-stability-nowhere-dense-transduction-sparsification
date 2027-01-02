module
public import SparseFO.PortNetwork

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {B X Y P : Type} {J : ℕ → Type} {O : X → X → Prop} {E : B → X → X → Prop}
  {c : ℕ} {H : Structures J}

inductive WireLang (B : Type) : ℕ → Type where
  | edge (b : B) : WireLang B 2

def WireData (E : B → X → X → Prop) : StructureOn (WireLang B) X
  | _,.edge b,v => E b (v 0) (v 1)

abbrev WireSource (B : Type) :=
  ∀ X : Type, (B → X → X → Prop) → (X → X → Prop) → Prop

def WireClass (K : WireSource B) : Structures (LineLang (WireLang B)) :=
  fun X D => ∃ E O, K X E O ∧ D = LineData (WireData E) O

def NetworkClass (K : WireSource B) : GraphOrderClass :=
  fun Y G R => ∃ X E O, K X E O ∧
    (⟨Y,G,R⟩ : Σ Z : Type, (Z → Z → Prop) × (Z → Z → Prop)) =
    ⟨Plug B X,Network E,HubOrder O⟩

def NetworkFO {I : Type} (i j : I) :
    Jack B → Jack B → Bare (LineLang (WireLang B)) I
  | .inl _,.inr _ | .inr _,.inl _ => .eq i j
  | .inr (.inl b),.inr (.inr d) =>
    if b = d then .atom (.inl (.edge b)) (Fin.cases i (fun _ => j)) else .neg (.eq i i)
  | .inr (.inr b),.inr (.inl d) =>
    if d = b then .atom (.inl (.edge d)) (Fin.cases j (fun _ => i)) else .neg (.eq i i)
  | _,_ => .neg (.eq i i)

def NetworkOrderFO {I : Type} (i j : I) (s t : Jack B) : Bare (LineLang (WireLang B)) I :=
  if s = .inl () ∧ t = .inl () then
    .atom (k := 2) (.inr (0,1)) (Fin.cases i (fun _ => j)) else .neg (.eq i i)

def BuildNetwork (a : Jack B ≃ Fin c) :
    CopyScheme (LineLang (WireLang B)) OrderedLang Empty c where
  domain _ := .eq () ()
  rel _ j t :=
    let i := j.2.1
    let k := j.2.2
    if j.1 then NetworkOrderFO i k (a.symm (t i)) (a.symm (t k))
    else NetworkFO i k (a.symm (t i)) (a.symm (t k))

theorem network_copy (E : B → X → X → Prop) (O : X → X → Prop) (a : Jack B ≃ Fin c) :
    ReadsCopy (BuildNetwork a) (LineData (WireData E) O) Empty.elim
      (fun z : Plug B X => (a z.1,z.2)) (OrderedData (Network E) (HubOrder O)) := by
  refine ⟨fun _ _ e => Prod.ext (a.injective (congrArg Prod.fst e)) (by have t := congrArg Prod.snd e; exact t),?_,?_⟩
  · intro i x
    exact ⟨fun _ => ⟨(a.symm i,x),Prod.ext (a.apply_symm_apply i) rfl⟩,fun _ => rfl⟩
  rintro n ⟨b,i,j⟩ v
  cases b
  · simp only [BuildNetwork,comp_apply,Equiv.symm_apply_apply,Bool.false_eq_true,ite_false]
    generalize h : (v i).1 = s
    generalize k : (v j).1 = t
    change _ ↔ Connect E (v i).1 (v j).1 (v i).2 (v j).2
    rw [h,k]
    rcases s with _|(_|_) <;> rcases t with _|(_|_) <;>
      simp only [NetworkFO, Connect] <;> try split
    all_goals simp_all [RealSat, LineData, WireData]
    all_goals rfl
  · simp only [BuildNetwork,comp_apply,Equiv.symm_apply_apply,ite_true]
    change _ ↔ HubOrder O (v i) (v j)
    unfold NetworkOrderFO
    split <;> simp_all [RealSat,LineData,HubOrder]
    rfl

variable {K : WireSource B}

theorem network_hosts [Finite B] (h : ∀ X E O, K X E O → Finite X ∧ ForestOrder O)
    (dep : MonadicallyDependent (WireClass K)) : OrderedHosts (NetworkClass K) := by
  let _ := Fintype.ofFinite (Jack B)
  refine ⟨?_,?_,?_,?_⟩
  · rintro Y G R ⟨X,E,O,k,e⟩
    cases e
    let _ := (h _ _ _ k).1
    infer_instance
  · rintro Y G R ⟨X,E,O,k,e⟩
    cases e
    exact network_simple E
  · rintro Y G R ⟨X,E,O,k,e⟩
    cases e
    exact hub_forest (h _ _ _ k).2
  apply copy_dependent (T := BuildNetwork (Fintype.equivFin (Jack B))) Fintype.card_pos dep
  · rintro X _ ⟨E,O,k,rfl⟩
    exact (h _ _ _ k).1
  rintro Y _ ⟨G,R,⟨X,E,O,k,e⟩,rfl⟩
  cases e
  exact ⟨_,_,⟨_,_,k,rfl⟩,_,_,network_copy E O _⟩

end
end SparseFO
