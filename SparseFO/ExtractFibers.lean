module
public import SparseFO.FiberNecessity

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X Y W P : Type} {L : ℕ → Type} {c n : ℕ} {E O : Y → Y → Prop}
  {D : StructureOn L W} {G : BaseFamily} {K : GraphOrderClass}
  (T : OrderedScheme L P c)

def BinaryArgs (x y : W) : Fin 2 → W := Fin.cases x (fun _ => y)
def BinaryHost (r : L 2) : TaggedTest P c :=
  fun i j => .subst id (BinaryArgs (.inl ()) (.inr ())) (T.rel 2 r (BinaryArgs i j))

theorem binary_host {M : P → Finset Y} {e : W → Fin c × Y}
    (t : ∀ n r v, RealSat (OrderedData E O) (T.rel n r (Prod.fst ∘ e ∘ v)) M
      (Prod.snd ∘ e ∘ v) ↔ D n r v) (r : L 2) (x y : W) :
    ReadTags (BinaryHost T r) E O M (e x) (e y) ↔ D 2 r (BinaryArgs x y) := by
  have a : Prod.fst ∘ e ∘ BinaryArgs x y = BinaryArgs (e x).1 (e y).1 := by
    funext i; cases i using Fin.cases <;> rfl
  have b : Prod.snd ∘ e ∘ BinaryArgs x y =
      AtTwo (e x).2 (e y).2 ∘ BinaryArgs (.inl ()) (.inr ()) := by
    funext i; cases i using Fin.cases <;> rfl
  have g := t _ r (BinaryArgs x y)
  rw [a,b] at g
  simpa only [ReadTags,HostEval,BinaryHost,RealSat,comp_id] using g

variable [Finite X] (F : X → X → Prop)

def FiberSample (n : ℕ) : ChainSum := ⟨X,F,fun _ _ => False,fun _ => n+1⟩

def MidPoint (n : ℕ) (x : X) : BlockPoint (FiberSample F n) := ⟨x,0⟩
def LeftPoint (x : X) (i : Fin n) : BlockPoint (FiberSample F n) :=
  ⟨x,⟨i.val+1,by change i.val+1 < n+1+1; omega⟩⟩
def RightPoint (x : X) (i : Fin n) : BlockPoint (FiberSample F n) :=
  ⟨x,⟨i.val+2,by change i.val+2 < n+1+1; omega⟩⟩

theorem left_not_center (x : X) (i : Fin n) :
    ¬ IsCenter (FiberSample F n) (LeftPoint F x i) :=
  fun h => Nat.succ_ne_zero _ (congrArg Fin.val h)

def FiberRelations (T : OrderedScheme PrivateLang P c) : FiberReader P c :=
  ⟨BinaryHost T .edge,BinaryHost T .owner,BinaryHost T .lt⟩

omit [Finite X] in
theorem relational_fibers {T : OrderedScheme PrivateLang P c}
    (t : ∀ Y D, PrivateRelations G Y D → ∃ X E O, K X E O ∧ OrderedOutput T E O D) :
    LongFibers K G (FiberRelations T) := by
  intro X _ F g s n
  let S := FiberSample F n
  obtain ⟨Y,E,O,m,M,e,j,_,r⟩ := t _ (PrivateData S) ⟨S,g,s,fun _ => Nat.succ_pos _,rfl⟩
  refine ⟨Y,E,O,m,⟨⟨M,e ∘ MidPoint F n,fun x i => e (LeftPoint F x i),
    fun x i => e (RightPoint F x i),fun x y p => congrArg Sigma.fst (j p),?_,?_,?_⟩⟩⟩
  · intro x y
    exact (binary_host T r .edge _ _).trans ⟨fun p => p.2.2,fun p => ⟨rfl,rfl,p⟩⟩
  · intro x y i
    exact (binary_host T r .owner _ _).trans
      ⟨fun p => p.2.2,fun p => ⟨rfl,left_not_center F _ _,p⟩⟩
  intro x i l
  apply (binary_host T r .lt _ _).trans
  have a : ¬ IsCenter S (RightPoint F x l) := fun e => Nat.succ_ne_zero _ (congrArg Fin.val e)
  exact ⟨fun g => by have : i.val+1 < l.val+2 := g.2.2.2; omega,
    fun g => ⟨left_not_center _ _ _,a,rfl,show i.val+1 < l.val+2 by omega⟩⟩

def HubPoint (n : ℕ) (x : X) : SidePoint (FiberSample F n) := ⟨(0,MidPoint F n x),.inl rfl⟩
def SideRow (x : X) (i : Fin n) : SidePoint (FiberSample F n) := ⟨(0,LeftPoint F x i),.inl rfl⟩
def SideCol (x : X) (i : Fin n) : SidePoint (FiberSample F n) :=
  ⟨(1,LeftPoint F x i),.inr (left_not_center _ _ _)⟩

theorem hub_edge (x y : X) :
    PrivateEdge (FiberSample F n) (HubPoint F n x) (HubPoint F n y) ↔ F x y := by
  constructor
  · rintro (m|m|m|m|m)
    · exact m.2.2
    · exact (m.2.1 rfl).elim
    · exact (m.2.1 rfl).elim
    · exact (m.2.2.1 rfl).elim
    exact (m.2.2.1 rfl).elim
  exact fun m => .inl ⟨rfl,rfl,m⟩

theorem hub_owns (x y : X) (i : Fin n) :
    PrivateEdge (FiberSample F n) (HubPoint F n x) (SideRow F y i) ↔ x = y := by
  have l := left_not_center F y i
  constructor
  · rintro (m|m|m|m|m)
    · exact (l m.2.1).elim
    · exact m.2.2
    · exact (l m.1).elim
    · exact (m.2.2.1 rfl).elim
    exact (by decide : (0 : Fin 2) ≠ 1) m.2.1 |>.elim
  exact fun m => .inr (.inl ⟨rfl,l,m⟩)

theorem side_ladder (x : X) (i j : Fin n) :
    PrivateEdge (FiberSample F n) (SideRow F x i) (SideCol F x j) ↔ i ≤ j := by
  have e : LeftPoint F x i = LeftPoint F x j ↔ i = j :=
    ⟨fun g => Fin.ext (Nat.add_right_cancel
      (show i.val+1 = j.val+1 from congrArg (fun z : BlockPoint (FiberSample F n) => z.2.val) g)),
       fun g => by rw [g]⟩
  have m : ¬ (LeftPoint F x i).2 = 0 := left_not_center _ _ _
  have l : ¬ (LeftPoint F x j).2 = 0 := left_not_center _ _ _
  constructor
  · rintro (p|p|p|p|p)
    · exact (m p.1).elim
    · exact (m p.1).elim
    · exact (l p.1).elim
    · rcases p.2.2.2 with z|z
      · exact (e.mp z).le
      have : i.val+1 < j.val+1 := z.2.2.2
      omega
    exact (by decide : (1 : Fin 2) ≠ 0) p.1 |>.elim
  intro q
  refine .inr (.inr (.inr (.inl ⟨rfl,rfl,m,?_⟩)))
  rcases q.eq_or_lt with p|p
  · exact .inl (e.mpr p)
  exact .inr ⟨m,l,rfl,show i.val+1 < j.val+1 by omega⟩

def FiberGraph (T : OrderedScheme EdgeOnly P c) : FiberReader P c :=
  ⟨BinaryHost T .edge,BinaryHost T .edge,BinaryHost T .edge⟩

omit [Finite X] in
theorem graph_fibers {T : OrderedScheme EdgeOnly P c}
    (t : ∀ Y D, PrivateGraphs G Y D → ∃ X E O, K X E O ∧ OrderedOutput T E O D) :
    LongFibers K G (FiberGraph T) := by
  intro X _ F g s n
  let S := FiberSample F n
  obtain ⟨Y,E,O,m,M,e,j,_,r⟩ := t _ (SingleEdge (PrivateEdge S)) ⟨S,g,s,fun _ => Nat.succ_pos _,rfl⟩
  refine ⟨Y,E,O,m,⟨⟨M,e ∘ HubPoint F n,fun x i => e (SideRow F x i),
    fun x i => e (SideCol F x i),?_,?_,?_,?_⟩⟩⟩
  · exact fun _ _ p => congrArg (fun z : SidePoint S => z.val.2.1) (j p)
  · exact fun x y => (binary_host T r .edge _ _).trans (hub_edge F x y)
  · exact fun x y i => (binary_host T r .edge _ _).trans (hub_owns F x y i)
  exact fun x i j => (binary_host T r .edge _ _).trans (side_ladder F x i j)

end
end SparseFO
