module
public import SparseFO.Contractions

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {L : ℕ → Type} {X Y Z B V P T : Type} {F : B → X → X → Prop} {d m n k : ℕ}
  {π : X → X}

def NearParts (π : X → X) (s : Finset X) : Set X := {x | π x ∈ s}
def FarParts (r : RedMap F d π) (s : Finset X) (n : ℕ) : Set X := {x | π x ∉ Spread r s n}

def CutRows (r : RedMap F d π) (s : Finset X) (n : ℕ) (T : Type) (p : (V → X) → Prop) :=
  ∀ {Y Z : Type} (v : Y → Z → V → X),
    (∀ i, Side (NearParts π s) (FarParts r s n) (fun a b => v a b i)) →
    RowsBy T (fun a b => p (v a b))

abbrev MarkedTest (L : ℕ → Type) (P V : Type) :=
  ∀ {X : Type}, StructureOn L X → (P → Finset X) → (V → X) → Prop

def LocalRows (p : MarkedTest L P V) (d n : ℕ) :=
  ∀ k : ℕ, ∃ T : Type, Finite T ∧
  ∀ {B X : Type} [Nonempty X] {F : B → X → X → Prop} {π : X → X} (r : RedMap F d π)
    (D : StructureOn L X), BinaryBasis D F → ∀ M (s : Finset X), s.card ≤ k → CutRows r s n T (p D M)

theorem rows_weaken {p : MarkedTest L P V} (h : LocalRows p d m) (le : m ≤ n) :
    LocalRows p d n := by
  intro k
  obtain ⟨T,t,g⟩ := h k
  refine ⟨T,t,?_⟩
  intro B X _ F π r D hD M s z Y Z v hv
  apply g r D hD M s z v
  exact fun i => side_pull (hv i) (fun _ u => u)
    (fun x u e => u (spread_mono r s le e)) id id

theorem flat_rows (r : RedMap F d π) (s : Finset X) (hk : s.card ≤ k)
    {v w : Y → Z → X} (a : Side (NearParts π s) (FarParts r s 1) v)
    (b : Side (NearParts π s) (FarParts r s 1) w)
    (q : X → X → Prop)
    (flat : ∀ x ∈ NearParts π s, ∀ y ∈ FarParts r s 1,
      ∀ z, π x = π z → (q x y ↔ q z y) ∧ (q y x ↔ q y z)) :
    RowsBy (Prop ⊕ Fin k) (fun i j => q (v i j) (w i j)) := by
  let c := fun x : ↥(NearParts π s) => Fin.castLE hk
    ((Fintype.equivFinOfCardEq (Fintype.card_coe s)) (⟨π x.val,x.property⟩ : ↥s))
  have key {x z} (h : (Sum.inr (c x) : Prop ⊕ Fin k) = Sum.inr (c z)) :
      π x.val = π z.val := by
    have e := Sum.inr.inj h
    exact congrArg Subtype.val ((Fintype.equivFinOfCardEq (Fintype.card_coe s)).injective
      (Fin.ext (congrArg (@Fin.val k) e)))
  have unary (p : Y → Z → Prop) (h : RowsBy Prop p) : RowsBy (Prop ⊕ Fin k) p := by
    obtain ⟨f,t⟩ := h
    exact ⟨Sum.inl ∘ f,fun i j g => t i j (Sum.inl.inj g)⟩
  rcases a with ⟨f,e⟩|⟨g,e⟩|⟨x,e⟩
  · rcases b with ⟨l,t⟩|⟨m,t⟩|⟨y,t⟩
    · apply unary
      exact ⟨fun i => q (f i) (l i),fun i j h z => by dsimp only; rw [e,e,t,t]; exact iff_of_eq h⟩
    · refine ⟨fun i => .inr (c (f i)),fun i j h z => ?_⟩
      dsimp only; rw [e,e,t,t]
      exact (flat _ (f i).property _ (m z).property _ (key h)).1
    apply unary
    exact ⟨fun i => q (f i) y,fun i j h z => by dsimp only; rw [e,e,t,t]; exact iff_of_eq h⟩
  · rcases b with ⟨l,t⟩|⟨m,t⟩|⟨y,t⟩
    · refine ⟨fun i => .inr (c (l i)),fun i j h z => ?_⟩
      dsimp only; rw [e,e,t,t]
      exact (flat _ (l i).property _ (g z).property _ (key h)).2
    · exact ⟨fun _ => .inl True,fun i j _ z => by dsimp only; rw [e,e,t,t]⟩
    exact ⟨fun _ => .inl True,fun i j _ z => by dsimp only; rw [e,e,t,t]⟩
  obtain ⟨f,t⟩ := side_unary b (q x)
  apply unary
  exact ⟨f,fun i j u z => by dsimp only; rw [e,e]; exact t i j u z⟩

theorem outside_near (r : RedMap F d π) (s : Finset X) {x y : X}
    (a : x ∈ NearParts π s) (b : y ∈ FarParts r s 1) : π y ∉ r.near (π x) :=
  fun p => b (mem_biUnion.mpr ⟨π x,a,p⟩)

def Vary (p : MarkedTest L P V) (s : Finset V) : MarkedTest L P V :=
  fun D M v => ∃ w, (∀ i ∉ s, w i = v i) ∧ p D M w


theorem local_congr {p q : MarkedTest L P V} (h : LocalRows p d n)
    (eq : ∀ {X : Type} (D : StructureOn L X) M v, p D M v ↔ q D M v) :
    LocalRows q d n := by
  have e : @p = @q := by funext X D M v; exact propext (eq D M v)
  exact e ▸ h

theorem red_local_exists {p : MarkedTest L P V} (h : LocalRows p d n) (i : V) :
    LocalRows (fun D M v => ∃ x, p D M (update v i x)) d (n+n) := by
  intro k
  obtain ⟨U,t,g⟩ := h (k * (d+1)^n)
  obtain ⟨W,w,f⟩ := h k
  refine ⟨Set U × W,inferInstance,?_⟩
  intro B X _ F π r D hD M s z Y Z v hv
  let l := NearParts π (Spread r s n)
  let o := FarParts r s n
  have sub : NearParts π s ⊆ l := fun _ e => spread_mono r s (Nat.zero_le n) e
  have sl : FarParts r s (n+n) ⊆ FarParts r (Spread r s n) n := by
    intro x
    simp only [FarParts,Set.mem_ofPred_eq,spread_add]
    exact id
  have so : FarParts r s (n+n) ⊆ o :=
    fun _ e a => e (spread_mono r s (Nat.le_add_right n n) a)
  obtain ⟨a,ha⟩ := g r D hD M (Spread r s n)
    (le_trans (spread_size r s n) (Nat.mul_le_mul_right _ z))
    (fun y : Y × ↥l => fun b : Z => update (v y.1 b) i y.2.val) (by
      intro j
      by_cases e : j = i
      · subst j; simp only [update_self]; exact Or.inl ⟨Prod.snd,fun _ _ => rfl⟩
      simp only [update_of_ne e]
      exact side_pull (hv j) sub sl Prod.fst id)
  obtain ⟨b,hb⟩ := f r D hD M s z
    (fun y : Y => fun b : Z × ↥o => update (v y b.1) i b.2.val) (by
      intro j
      by_cases e : j = i
      · subst j; simp only [update_self]; exact Or.inr (Or.inl ⟨Prod.snd,fun _ _ => rfl⟩)
      simp only [update_of_ne e]
      exact side_pull (hv j) (fun _ t => t) so id Prod.fst)
  let c := fun y => (Set.range fun x => a (y,x),b y)
  have step (y y') (e : c y = c y') (u : Z) (x : X) (t : p D M (update (v y u) i x)) :
      ∃ w, p D M (update (v y' u) i w) := by
    by_cases hx : x ∈ l
    · have m : a (y,⟨x,hx⟩) ∈ (c y').1 := by rw [← e]; exact ⟨_,rfl⟩
      obtain ⟨w,j⟩ := m
      exact ⟨w.val,(ha _ _ j.symm u).mp t⟩
    exact ⟨x,(hb _ _ (congrArg Prod.snd e) (u,⟨x,hx⟩)).mp t⟩
  exact ⟨c,fun y y' e u => ⟨fun ⟨x,t⟩ => step y y' e u x t,
    fun ⟨x,t⟩ => step y' y e.symm u x t⟩⟩

theorem local_vary {p : MarkedTest L P V} (h : LocalRows p d n) (s : Finset V) :
    ∃ m, LocalRows (Vary p s) d m := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨n,local_congr h ?_⟩
    intro X D M v
    exact ⟨fun t => ⟨v,fun _ _ => rfl,t⟩,fun ⟨w,e,t⟩ =>
      (show w = v from funext fun i => e i (notMem_empty _)) ▸ t⟩
  | @insert i s _ ih =>
    obtain ⟨m,t⟩ := ih
    refine ⟨_,local_congr (red_local_exists t i) ?_⟩
    intro X D M v
    constructor
    · rintro ⟨x,w,eq,u⟩
      refine ⟨w,fun j hj => ?_,u⟩
      obtain ⟨a,b⟩ := not_or.mp (mt mem_insert.mpr hj)
      rw [eq _ b,update_of_ne a]
    rintro ⟨w,eq,u⟩
    refine ⟨w i,w,fun j hj => ?_,u⟩
    by_cases e : j = i
    · subst j; simp
    rw [update_of_ne e]
    exact eq _ (by simp [e,hj])

end
end SparseFO
