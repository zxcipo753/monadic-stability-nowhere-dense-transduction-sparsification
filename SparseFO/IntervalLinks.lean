module
public import SparseFO.IntervalRows

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
variable {n : ℕ} {Y B : Type} {T : RowTests n} {R : Fin n → Y → Prop}
    (p : B → KeptRow T → Fin n → Bool)

/-- The row counters stored in the directory are also the names used by
the output of each right-side search. -/
def foundLinks (b : B) (x : KeptRow T) := discoverRows T (p b x)

def linkCalls (b : B) := ∑ x, (foundLinks p b x).2

def trueLinks (b : B) :=
  ((univ ×ˢ univ).filter (fun z : KeptRow T × KeptRow T => p b z.1 z.2.val = true)).card

variable (h : RowsCorrect T R) (ok : ∀ b x, RowInvariant R (p b x))
include h ok

theorem found_links (b : B) (x y : KeptRow T) :
    y.val.val ∈ (foundLinks p b x).1 ↔ p b x y.val = true := by
  rw [foundLinks,(discover_rows h (ok b x)).1]
  constructor
  · rintro ⟨k,eq,yes⟩
    have e : k = y := Subtype.ext (Fin.ext eq)
    exact e ▸ yes
  exact fun yes => ⟨_,rfl,yes⟩

theorem link_calls (b : B) :
    linkCalls p b ≤ Fintype.card (KeptRow T) + 2*probeHeight n*trueLinks p b := by
  unfold linkCalls trueLinks
  rw [sum_indicator,sum_product]
  calc
    _ ≤ ∑ x, (1+2*probeHeight n*(discoverRows T (p b x)).1.length) :=
      sum_le_sum fun x _ => (discover_rows h (ok b x)).2.2
    _ = _ := by
      rw [sum_add_distrib,← mul_sum]
      simp only [sum_const,card_univ,smul_eq_mul,mul_one]
      congr 2
      exact sum_congr rfl fun x _ => (discover_size h (ok b x)).trans (sum_indicator _ _)

omit h ok in
theorem links_in_graph {U N : Type} [Fintype B] (D : BitTables U B N (KeptRow T))
    (eq : ∀ b x y, p b x y.val = D.edge b x y) (b : B) :
    trueLinks p b ≤ IncCount (Edge (ReadBits D)) univ univ := by
  rw [← incidence_product]
  refine card_le_card_of_injOn (fun z => (Vertex.left b z.1,Vertex.right b z.2)) ?_ ?_
  · intro z hz
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,?_⟩
    exact ⟨rfl,(eq b z.1 z.2).symm.trans (mem_filter.mp hz).2⟩
  intro x _ y _ e
  simpa only [Prod.mk.injEq,Vertex.left.injEq,Vertex.right.injEq,true_and,Prod.ext_iff] using e

end SparseFO
