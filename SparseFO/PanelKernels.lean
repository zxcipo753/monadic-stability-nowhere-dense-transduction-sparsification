module
public import SparseFO.PaddedTags
public import SparseFO.EntryNumbers

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable {s : BuiltPanel D} {A : ∀ o, StructureOn L (X o)}
    {c : PanelCodes s} {P : SortBook L (IndexTag s) (PadWidth c)}

structure BookFit (A : ∀ o, StructureOn L (X o)) (c : PanelCodes s)
    (P : SortBook L (IndexTag s) (PadWidth c)) : Prop where
  ground : ReadsGround c P.real
  live : ∀ o i a, LiveCode P (A o) i a → ∃ x, PadReads c o i a x
  other : ∀ o i a x, i ≠ P.real → PadReads c o i a x → LiveCode P (A o) i a
  kernel : ∀ o i a b x y, LiveCode P (A o) i a → LiveCode P (A o) i b →
    PadReads c o i a x → PadReads c o i b y →
      (Interp (A o) (QKernel P i) (Sum.elim a b) ↔ x = y)

theorem fit_book [Encodable (Σ n, L n)] (pull : RealPull A D) (i : IndexTag s) (e : ReadsGround c i) :
    ∃ P : SortBook L (IndexTag s) (PadWidth c), P.real = i ∧ PrintedBook L P ∧ BookFit A c P := by
  have dom := pad_live c pull
  have ker := pad_same c pull
  choose d h using fun i => family_number (dom i)
  choose r g using fun i => family_number (ker i)
  let B : SortBook L (IndexTag s) (PadWidth c) := ReadBook L _ i d r
  have first (o a) (t : LiveCode B (A o) i a) : PadReads c o i a (.inl (a 0)) := by
    unfold LiveCode QDom at t
    rw [ite_eq_left (show i = B.real from rfl)] at t
    have eq : TrimPad c i a = fun _ => a 0 := funext fun j => t (PadSlot c i j)
    unfold PadReads; rw [eq]; exact (e o _ _).mpr rfl
  refine ⟨B,rfl,⟨i,d,r,rfl⟩,e,?_,?_,?_⟩
  · intro o l a t
    by_cases ne : l = i
    · subst l; exact ⟨_,first _ _ t⟩
    unfold LiveCode QDom at t
    rw [ite_eq_right (show l ≠ B.real from ne)] at t
    exact (h l o a).mp t
  · intro o l a x ne t
    unfold LiveCode QDom
    rw [ite_eq_right ne]
    exact (h l o _).mpr ⟨_,t⟩
  intro o l a b x y ha hb u v
  by_cases ne : l = i
  · subst l
    rw [QKernel,ite_eq_left (show i = B.real from rfl)]
    have hx : x = .inl (a 0) := (c i).single _ _ _ _ u (first _ _ ha)
    have hy : y = .inl (b 0) := (c i).single _ _ _ _ v (first _ _ hb)
    rw [hx,hy]
    exact (Sum.inl.injEq _ _).to_iff.symm
  rw [QKernel,ite_eq_right (show l ≠ B.real from ne)]
  apply (g l o (Sum.elim a b)).trans
  exact ⟨fun ⟨_,f,w⟩ => ((c l).single _ _ _ _ u f).trans ((c l).single _ _ _ _ w v),
    by rintro rfl; exact ⟨_,u,v⟩⟩

variable (h : BookFit A c P)
include h

theorem fit_rows (o i a b x y) (ha : LiveCode P (A o) i a) (hb : LiveCode P (A o) i b)
    (u : PadReads c o i a x) (v : PadReads c o i b y) :
    CodeRow P (A o) i a = CodeRow P (A o) i b ↔ x = y := by
  constructor
  · intro e
    have t : CodeRow P (A o) i a b := by rw [e]; exact ⟨hb,(h.kernel _ _ _ _ _ _ hb hb v v).mpr rfl⟩
    exact (h.kernel _ _ _ _ _ _ ha hb u v).mp t.2
  rintro rfl
  funext w
  apply propext
  unfold CodeRow
  apply and_congr_right
  intro hw
  obtain ⟨z,g⟩ := h.live _ _ _ hw
  rw [h.kernel _ _ _ _ _ _ ha hw u g,h.kernel _ _ _ _ _ _ hb hw v g]

theorem fit_kernels (o : Ω) : ValidKernels P (A o) := by
  intro i a b ha hb
  obtain ⟨x,u⟩ := h.live _ _ _ ha
  obtain ⟨y,v⟩ := h.live _ _ _ hb
  exact (h.kernel _ _ _ _ _ _ ha hb u v).trans (fit_rows h _ _ _ _ _ _ ha hb u v).symm

end
end SparseFO
