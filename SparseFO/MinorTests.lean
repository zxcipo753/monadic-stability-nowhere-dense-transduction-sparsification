module
public import SparseFO.DefinableCuts

@[expose] public section
open Finset Function
open scoped Classical
namespace SparseFO

variable {L : ℕ → Type} {X I : Type} {E : X → X → Prop} {r n : ℕ} {x y : X}

/-- A reversed walk starts at a contact and ends at the branch center.
A repeated vertex pads a short walk. -/
def ToCenter (E : X → X → Prop) (x : X) : (r : ℕ) → (Fin (r+1) → X) → Prop
  | 0, p => p 0 = x
  | r+1, p => (p 0 = p 1 ∨ E (p 1) (p 0)) ∧ ToCenter E x r (p ∘ Fin.succ)

theorem list_path {P : X → Prop} (w : Within E P x r y) :
    ∃ p : Fin (r+1) → X, p 0 = y ∧ ToCenter E x r p ∧ ∀ i, P (p i) := by
  induction r generalizing y with
  | zero => exact ⟨fun _ => x,w.2,rfl,fun _ => w.1⟩
  | succ r ih =>
    have last : ∃ z, Within E P x r z ∧ (y = z ∨ E z y) := by
      rcases w with h|⟨_,z,h,e⟩
      · exact ⟨y,h,Or.inl rfl⟩
      exact ⟨z,h,Or.inr e⟩
    obtain ⟨z,h,e⟩ := last
    obtain ⟨p,t,g,m⟩ := ih h
    refine ⟨Fin.cons y p,rfl,⟨?_,g⟩,Fin.cases (within_end w) m⟩
    change y = p 0 ∨ E (p 0) y
    rwa [t]

theorem listed_reach {P : X → Prop} {p : Fin (r+1) → X} (w : ToCenter E x r p)
    (m : ∀ i, P (p i)) : P x ∧ ∀ i, Within E P x r (p i) := by
  induction r with
  | zero =>
    have eq : p 0 = x := w
    exact ⟨eq ▸ m 0,fun i => ⟨eq ▸ m 0,by rw [show i = 0 from Fin.ext (by omega),eq]⟩⟩
  | succ r ih =>
    obtain ⟨a,g⟩ := ih w.2 (fun i => m i.succ)
    refine ⟨a,?_⟩
    intro i
    cases i using Fin.cases with
    | succ i => exact Or.inl (g i)
    | zero =>
      rcases w.1 with e|e
      · rw [e]; exact Or.inl (g 0)
      exact Or.inr ⟨m 0,p 1,g 0,e⟩

abbrev BranchSlot (n r : ℕ) := Fin n × Bool × Fin (r+1)
abbrev MinorSlot (n r : ℕ) := Fin n ⊕ (Fin n × BranchSlot n r)
abbrev TrackSlot (i j : Fin n) (b : Bool) (k : Fin (r+1)) : MinorSlot n r :=
  .inr (i,j,b,k)

def MinorWitness (E : X → X → Prop) (r n : ℕ) (w : MinorSlot n r → X) :=
  (∀ i j b, ToCenter E (w (.inl i)) r (w ∘ TrackSlot i j b)) ∧
  (∀ i j, i ≠ j → ∀ u v, w (.inr (i,u)) ≠ w (.inr (j,v))) ∧
  ∀ i j, i ≠ j → E (w (TrackSlot i j false 0)) (w (TrackSlot j i true 0))

theorem minor_witness : CliqueMinor E r n ↔ ∃ w, MinorWitness E r n w := by
  constructor
  · rintro ⟨S,c,m,sep,path,meet⟩
    have contacts (i j) : ∃ x y, S i x ∧ S j y ∧ (i ≠ j → E x y) := by
      by_cases e : i = j
      · exact ⟨c i,c j,m i,m j,fun h => (h e).elim⟩
      obtain ⟨x,y,h,k,g⟩ := meet i j e
      exact ⟨x,y,h,k,fun _ => g⟩
    choose x y a b e using contacts
    let z := fun i j (d : Bool) => if d then y j i else x i j
    have inS (i j d) : S i (z i j d) := by
      cases d
      · exact a i j
      exact b j i
    choose p endp walk stay using fun i j d => list_path (path i _ (inS i j d))
    let w : MinorSlot n r → X := Sum.elim c fun t => p t.1 t.2.1 t.2.2.1 t.2.2.2
    refine ⟨w,fun i j d => walk i j d,?_,?_⟩
    · rintro i j ne ⟨l,d,k⟩ ⟨u,f,v⟩ eq
      exact ne (sep _ _ (w (.inr (i,l,d,k))) (stay i l d k) (eq.symm ▸
        (show S j (w (.inr (j,u,f,v))) from stay j u f v)))
    intro i j ne
    change E (p i j false 0) (p j i true 0)
    rw [endp,endp]
    exact e i j ne
  rintro ⟨w,h,sep,e⟩
  let S := fun i x => ∃ u, w (.inr (i,u)) = x
  have g (i j b) := listed_reach (P := S i) (h i j b) (fun k => ⟨(j,b,k),rfl⟩)
  refine ⟨S,fun i => w (.inl i),fun i => (g i i false).1,?_,?_,?_⟩
  · rintro i j _ ⟨u,rfl⟩ ⟨v,t⟩
    exact Classical.byContradiction fun ne => sep i j ne u v t.symm
  · rintro i _ ⟨⟨j,b,k⟩,rfl⟩
    exact (g i j b).2 k
  exact fun i j ne => ⟨_,_,⟨(j,false,0),rfl⟩,⟨(i,true,0),rfl⟩,e i j ne⟩

def EdgeInstance (p : Bare L TwoRoles) (i j : I) : Bare L I := .subst id (AtTwo i j) p

theorem edge_instance (D : StructureOn L X) (p : Bare L TwoRoles) (i j : I) (w : I → X) :
    Interp D (EdgeInstance p i j) w ↔ AtPair D p (w i) (w j) := by
  have e : w ∘ AtTwo i j = AtTwo (w i) (w j) := by funext k; cases k <;> rfl
  have u : (Empty.elim : Empty → Finset X) = fun _ => ∅ := funext fun z => z.elim
  simp only [Interp,AtPair,EdgeInstance,RealSat,comp_id,e,u]

def WalkTest (p : Bare L TwoRoles) (i : I) : (r : ℕ) → (Fin (r+1) → I) → Bare L I
  | 0, f => .eq (f 0) i
  | r+1, f => .conj (.neg (.conj (.neg (.eq (f 0) (f 1)))
      (.neg (EdgeInstance p (f 1) (f 0))))) (WalkTest p i r (f ∘ Fin.succ))

theorem walk_test (D : StructureOn L X) (p : Bare L TwoRoles) (i : I)
    (f : Fin (r+1) → I) (w : I → X) :
    Interp D (WalkTest p i r f) w ↔ ToCenter (AtPair D p) (w i) r (w ∘ f) := by
  induction r with
  | zero => exact Iff.rfl
  | succ r ih =>
    rw [WalkTest,ToCenter]
    apply and_congr _ (ih _)
    change (¬ ((¬ w (f 0) = w (f 1)) ∧ ¬ Interp D (EdgeInstance p (f 1) (f 0)) w)) ↔ _
    rw [edge_instance]
    simp only [comp_apply]
    tauto

abbrev Different (n : ℕ) := {z : Fin n × Fin n // z.1 ≠ z.2}

def MinorFormula (p : Bare L TwoRoles) (r n : ℕ) : Bare L Empty :=
  let q : Bare L (MinorSlot n r) := .conj
    (.allOf fun i => .allOf fun j => .allOf fun b =>
      WalkTest p (.inl i) r (TrackSlot i j b))
    (.conj (.allOf fun d : Different n => .allOf fun u => .allOf fun v =>
      .neg (.eq (.inr (d.val.1,u)) (.inr (d.val.2,v))))
      (.allOf fun d : Different n => EdgeInstance p
        (TrackSlot d.val.1 d.val.2 false 0) (TrackSlot d.val.2 d.val.1 true 0)))
  .ex (I := MinorSlot n r) (.subst id Sum.inl q)

theorem minor_formula (D : StructureOn L X) (p : Bare L TwoRoles) (r n : ℕ) :
    Interp D (MinorFormula p r n) Empty.elim ↔ CliqueMinor (AtPair D p) r n := by
  rw [minor_witness]
  apply exists_congr
  intro w
  refine and_congr (forall_congr' fun i => forall_congr' fun j =>
    forall_congr' fun b => walk_test (I := MinorSlot n r) D p (.inl i) (TrackSlot (r := r) i j b) w) (and_congr ?_ ?_)
  · exact ⟨fun h i j ne => h ⟨(i,j),ne⟩,fun h d => h _ _ d.property⟩
  exact ⟨fun h i j ne => (edge_instance D p (TrackSlot i j false 0) (TrackSlot j i true 0) w).mp (h ⟨(i,j),ne⟩),
    fun h d => (edge_instance D p (TrackSlot d.val.1 d.val.2 false 0) (TrackSlot d.val.2 d.val.1 true 0) w).mpr (h _ _ d.property)⟩

end SparseFO
