module
public import SparseFO.Serialize
public import SparseFO.QuotedTests

@[expose] public section
open Function Finset
namespace SparseFO
variable {L : ℕ → Type} {X V W P J : Type} {D : StructureOn L X}

def ListSub : {P V W : Type} → RealFO L P V → (P → List W) → (V → W) → Bare L W
  | _,_,_,.eq i j,_,f => .eq (f i) (f j)
  | _,_,_,.atom r g,_,f => .atom r (f ∘ g)
  | _,_,_,.mark i j,m,f => .neg (.allOf fun z : Fin (m i).length => .neg (.eq (f j) ((m i).get z)))
  | _,_,_,.neg p,m,f => .neg (ListSub p m f)
  | _,_,_,.conj p q,m,f => .conj (ListSub p m f) (ListSub q m f)
  | _,_,_,@RealFO.allOf _ _ _ J _ p,m,f => .allOf fun i : J => ListSub (p i) m f
  | _,_,W,@RealFO.ex _ _ _ J _ p,m,f =>
    .ex (I := J) (ListSub p (fun i => (m i).map (Sum.inr : W → J ⊕ W)) (Sum.map (id : J → J) f))
  | _,_,_,.subst g h p,m,f => ListSub p (m ∘ g) (f ∘ h)

def ListedBy (m : P → List W) (v : W → X) (a : P → Finset X) :=
  ∀ i x, x ∈ a i ↔ ∃ j ∈ m i, x = v j

theorem list_sub (p : RealFO L P V) (m : P → List W) (v : W → X) (f : V → W)
    (a : P → Finset X) (h : ListedBy m v a) :
    Interp D (ListSub p m f) v ↔ RealSat D p a (v ∘ f) := by
  induction p generalizing W with
  | eq | atom => exact Iff.rfl
  | mark i j =>
    change (¬ ∀ z, ¬ v (f j) = v ((m i).get z)) ↔ v (f j) ∈ a i
    rw [h]
    simp only [not_forall,not_not]
    constructor
    · exact fun ⟨z,g⟩ => ⟨_,List.get_mem _ z,g⟩
    rintro ⟨u,k,e⟩
    obtain ⟨z,rfl⟩ := List.mem_iff_get.mp k
    exact ⟨z,e⟩
  | neg _ ih => exact not_congr (ih _ _ _ _ h)
  | conj _ _ ih jh => exact and_congr (ih _ _ _ _ h) (jh _ _ _ _ h)
  | allOf _ ih => exact forall_congr' fun i => ih i _ _ _ _ h
  | subst g _ _ ih => exact ih _ _ _ _ (fun i => h (g i))
  | @ex P V J _ p ih =>
    apply exists_congr
    intro u
    have lift : ListedBy (fun i => (m i).map (Sum.inr : W → J ⊕ W)) (Sum.elim u v) a := by
      intro i x
      rw [h]
      simp
    apply (ih _ _ (Sum.map id f) _ lift).trans
    rw [show Sum.elim u v ∘ Sum.map id f = Sum.elim u (v ∘ f) by funext i; cases i <;> rfl]

structure LadderQuery (L : ℕ → Type) where
  palette : Type
  [small : Finite palette]
  test : BlockFO L palette 1 1
  len : palette → ℕ

attribute [instance] LadderQuery.small

abbrev MarkSlots (q : LadderQuery L) := Σ i, Fin (q.len i)
abbrev QuerySlots (q : LadderQuery L) (n : ℕ) := MarkSlots q ⊕ (Fin n ⊕ Fin n)

def MarkList (q : LadderQuery L) (n : ℕ) (i : q.palette) : List (QuerySlots q n) :=
  (List.finRange (q.len i)).map fun j => .inl ⟨i,j⟩

def RowSlots (q : LadderQuery L) {n : ℕ} (i j : Fin n) :
    Fin 1 ⊕ Fin 1 → QuerySlots q n :=
  Sum.elim (fun _ => .inr (.inl i)) (fun _ => .inr (.inr j))

def ForbidLadder (q : LadderQuery L) (n : ℕ) : Bare L Empty :=
  QEvery (.neg (.allOf fun i : Fin n => .allOf fun j : Fin n =>
    QIff (ListSub q.test (MarkList q n) (RowSlots q i j)) (QConst (i ≤ j))))

def AnswerBound (h : LadderBook L) (q : LadderQuery L) := h q.palette q.test

theorem forbid_ladder (q : LadderQuery L) (D : StructureOn L X) (n : ℕ) :
    Interp D (ForbidLadder q n) Empty.elim ↔
    ∀ v : QuerySlots q n → X, ∀ m, ListedBy (MarkList q n) v m →
    ¬ ∀ i j : Fin n, RealSat D q.test m (v ∘ RowSlots q i j) ↔ i ≤ j := by
  classical
  rw [ForbidLadder,q_every]
  apply forall_congr'
  intro v
  have eq (m) (h : ListedBy (MarkList q n) v m) (i j : Fin n) :
      Interp D (QIff (ListSub q.test (MarkList q n) (RowSlots q i j)) (QConst (i ≤ j))) v ↔
      (RealSat D q.test m (v ∘ RowSlots q i j) ↔ i ≤ j) := by
    rw [q_iff,list_sub _ _ _ _ _ h,q_const]
  constructor
  · exact fun g m h e => g fun i j => (eq m h i j).mpr (e i j)
  intro g e
  let m := fun i => ((MarkList q n i).map v).toFinset
  have h : ListedBy (MarkList q n) v m := by
    intro i x
    simp [m,eq_comm]
  exact g m h (fun i j => (eq m h i j).mp (e i j))

theorem gamma_forbids {h : LadderBook L} (mem : Gamma h X D) (q : LadderQuery L) :
    Interp D (ForbidLadder q (AnswerBound h q + 1)) Empty.elim := by
  rw [forbid_ladder]
  intro v m _ g
  apply mem.2 q.palette q.test m
  refine ⟨fun i _ => v (.inr (.inl i)),fun j _ => v (.inr (.inr j)),fun i j => ?_⟩
  have e : v ∘ RowSlots q i j = Sum.elim (fun _ => v (.inr (.inl i)))
      (fun _ => v (.inr (.inr j))) := by funext k; cases k <;> rfl
  have t := g i j
  rw [e] at t
  exact t

theorem queries_gamma [Nonempty X] (h : LadderBook L)
    (all : ∀ q, Interp D (ForbidLadder q (AnswerBound h q + 1)) Empty.elim) :
    Gamma h X D := by
  refine ⟨inferInstance,?_⟩
  rintro P _ f m ⟨a,b,g⟩
  let q : LadderQuery L := ⟨P,f,fun i => EnumSize ↥(m i)⟩
  let v : QuerySlots q (AnswerBound h q + 1) → X := Sum.elim
    (fun z => ((IndexEnum ↥(m z.1)).symm z.2).val)
    (Sum.elim (fun i => a i 0) (fun j => b j 0))
  have sub : ListedBy (MarkList q (AnswerBound h q + 1)) v m := by
    intro i x
    constructor
    · intro e
      refine ⟨.inl ⟨i,IndexEnum ↥(m i) ⟨x,e⟩⟩,List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩,?_⟩
      exact congrArg Subtype.val ((IndexEnum ↥(m i)).symm_apply_apply ⟨x,e⟩).symm
    rintro ⟨_,t,rfl⟩
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp t
    exact ((IndexEnum ↥(m i)).symm j).property
  apply (forbid_ladder _ _ _).mp (all q) v m sub
  intro i j
  have eq : v ∘ RowSlots q i j = Sum.elim (a i) (b j) := by
    funext k
    rcases k with k|k <;> rw [Subsingleton.elim k 0] <;> rfl
  rw [eq]
  exact g i j

end SparseFO
