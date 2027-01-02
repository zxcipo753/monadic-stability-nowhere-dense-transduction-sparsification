module
public import SparseFO.ProductPairs

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {X : Type} {D : StructureOn L X} {w n : ℕ}

def ProductLevel (L : ℕ → Type) (w n : ℕ) :
    ∀ i, SortEntry (ProductBook L w) Fin.val i :=
  Fin.cases (.origin rfl) fun i =>
    .pair i.castSucc 0 (n+1) (AppendTable L i) (Nat.lt_succ_self _) (Nat.zero_lt_succ _)
      (Nat.zero_lt_succ _)

theorem product_level (w : ℕ) (few : ∀ f : Fin (n+1) → X, ¬ Injective f) (i : Slots w) :
    Interp D (EntryCheck (ProductLevel L w n i)) Empty.elim := by
  cases i using Fin.cases with
  | zero => exact (q_const True D Empty.elim).mpr trivial
  | succ j =>
    rw [ProductLevel,Fin.cases_succ]
    refine ⟨(typed_table _ (AppendTable L j) (TripleTags j) D).mpr
      ⟨product_table _ _,fun v h => ((append_expr j v).mp h).1⟩,?_⟩
    exact (pair_tests (AppendExpr L j) _ _ _ _ D).mpr
      ⟨append_surjective j D,append_child j D,append_parents j D,append_exclusion j few⟩

abbrev Fits (L : ℕ → Type) (w : ℕ) := ∀ k, L (k+1) → k ≤ w

def FieldTable (L : ℕ → Type) (j : Slots w) : RawTable L (Slots w) (Slots w) TwoRoles :=
  fun t => .conj (QConst (t (.inr ()) = 0)) (.eq (.inl (),j) (.inr (),0))

def BitTable (a : Fits L w) (s : PositiveSymbols L) :
    RawTable L (Slots w) (Slots w) Unit :=
  fun _ => .atom s.2 (fun i => ((),Fin.castLE (Nat.succ_le_succ (a _ s.2)) i))

abbrev Fallback (a : Fits L w) (n : ℕ) :
    Description L (Slots w) (Slots w) (PositiveSymbols L) (Slots w) where
  book := ProductBook L w
  level := Fin.val
  step := ProductLevel L w n
  colors := BitTable a
  pairs := FieldTable L
  bound _ := 2
  positive _ := by decide
  reader k r := .ex (.conj (.unary (.inr ⟨k,r⟩) 0)
    (Conjoin (fun i => .binary (Fin.castLE (Nat.succ_le_succ (a k r)) i) 0 i.succ)
      (List.finRange (k+1))))

theorem field_truth (a : Fits L w) (n : ℕ) (j : Slots w) (x y : ProductNode w D) :
    (QFacts (Fallback a n) D).binary j x y ↔ y.1 = 0 ∧ Contents x j = Contents y 0 := by
  apply (product_eval D (FieldTable L j) (AtTwo x y)).trans
  exact and_congr (q_const _ _ _) Iff.rfl

theorem field_ban (a : Fits L w) (n : ℕ) (D : StructureOn L X) (j : Slots w) :
    ¬ RectangleOf ((QFacts (Fallback a n) D).binary j) 2 := by
  rintro ⟨x,y,_,inj,e⟩
  obtain ⟨t,h⟩ := (field_truth a n j _ _).mp (e 0 0)
  obtain ⟨u,g⟩ := (field_truth a n j _ _).mp (e 0 1)
  obtain ⟨b,hb⟩ := (real_range _ _).mp t
  obtain ⟨c,hc⟩ := (real_range _ _).mp u
  rw [← hb,real_contents] at h
  rw [← hc,real_contents] at g
  have eq : b = c := h.symm.trans g
  exact (show (0 : Fin 2) ≠ 1 by decide) (inj (hb.symm.trans (by rw [eq]; exact hc)))

theorem full_tuple (D : StructureOn L X) {k : ℕ} (le : k ≤ w) (v : Fin (k+1) → X) :
    ∃ x : ProductNode w D, ∀ i, Contents x (Fin.castLE (Nat.succ_le_succ le) i) = v i := by
  let a : Slots w → X := fun j => if h : j.val < k+1 then v ⟨j.val,h⟩ else v 0
  let last : Slots w := ⟨w,Nat.lt_succ_self _⟩
  have live : LiveCode (ProductBook L w) D last a := by
    apply (product_live _ _ _).mpr
    exact fun j g => ((Nat.not_lt_of_le (Nat.le_of_lt_succ j.isLt)) g).elim
  let x := QMk (ProductBook L w) D last a live
  refine ⟨x,?_⟩
  have e : Contents x = a := product_contents (i := last) ⟨live,rfl⟩
  intro i
  rw [e]
  simp [a,i.isLt]

theorem fallback_read (a : Fits L w) (n : ℕ) (D : StructureOn L X) :
    ReadsInput (Fallback a n) D := by
  intro k r v
  let G := QFacts (Fallback a n) D
  let y := QReal (ProductBook L w) D ∘ v
  let f := Fin.castLE (Nat.succ_le_succ (a k r))
  have bit (x : ProductNode w D) :
      G.unary (.inr ⟨k,r⟩) x ↔ D (k+1) r (Contents x ∘ f) :=
    product_eval D (BitTable a ⟨k,r⟩) (Point x)
  have field (x : ProductNode w D) (i : Fin (k+1)) :
      G.binary (f i) x (y i) ↔ Contents x (f i) = v i := by
    apply (field_truth a n _ _ _).trans
    rw [show y i = QReal (ProductBook L w) D (v i) from rfl,real_contents]
    exact and_iff_right rfl
  change Sat G (.ex (.conj (.unary (.inr ⟨k,r⟩) 0)
    (Conjoin (fun i => .binary (f i) 0 i.succ) (List.finRange (k+1))))) y ↔ _
  simp only [Sat,conjoin_sat,List.mem_finRange,true_implies,Fin.cons_zero,Fin.cons_succ,
    field,bit]
  constructor
  · rintro ⟨x,e,g⟩
    exact (show Contents x ∘ f = v from funext g) ▸ e
  intro h
  obtain ⟨x,g⟩ := full_tuple D (a k r) v
  exact ⟨x,by rw [show Contents x ∘ f = v from funext g]; exact h,g⟩

theorem fallback_passes [Finite (PositiveSymbols L)] (a : Fits L w)
    (few : ∀ f : Fin (n+1) → X, ¬ Injective f) :
    Interp D (LocalOK (Fallback a n)) Empty.elim :=
  (local_ok _ _).mpr ⟨product_valid D w,product_level w few,fun _ => product_table D _,
    fun _ => product_table D _,field_ban a n D,fallback_read a n D⟩

end SparseFO
