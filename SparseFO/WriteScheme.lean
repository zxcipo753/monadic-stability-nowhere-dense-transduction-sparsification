module
public import SparseFO.SchemeNumbers

@[expose] public section
open Function Filter Finset
open Encodable
namespace SparseFO
section

variable {L : ℕ → Type} [Encodable (Σ n, L n)]
    [Encodable (PositiveSymbols L)] [Fintype (PositiveSymbols L)]
    {t w u b : ℕ}

theorem write_scheme (P : SortBook L (Fin t) (Fin (w+1))) (l : Fin t → ℕ)
    (e : ∀ i, SortEntry P l i)
    (g : Fin u → RawTable L (Fin t) (Fin (w+1)) Unit)
    (h : Option (Fin b) → RawTable L (Fin t) (Fin (w+1)) TwoRoles)
    (m : ℕ) (p : ∀ n, L (n+1) → Sentence (Fin t ⊕ Fin u) (Option (Fin b)) Empty (n+1))
    (book : PrintedBook L P) (pr : ∀ i, PrintedEntry (e i)) (a : ∀ i, PrintedTable L (g i))
    (d : ∀ i, PrintedTable L (h i)) :
    ∃ z, ParseScheme L z = some (WrittenScheme L
      ⟨P,l,e,g,h,fun _ => m+1,fun _ => Nat.succ_pos _,p⟩) := by
  obtain ⟨i,dom,ker,rfl⟩ := book
  obtain ⟨z,step⟩ := gather_steps L _ l e pr
  unfold PrintedTable at a d
  choose x hx using a
  choose y hy using d
  let f : PositiveSymbols L → FormulaCode := fun j => WriteText (p j.1 j.2)
  let body : WrittenData L t u b := (i,dom,ker,l,z,x,y,m,f)
  refine ⟨_,(parse_written L w body).trans ?_⟩
  have eq : (fun n r => TextOf (Fin t ⊕ Fin u) (Option (Fin b)) n (f ⟨n,r⟩)) = p :=
    funext fun n => funext fun r => eq_of_heq (text_of (p n r) _ rfl)
  unfold body DecodeWritten
  dsimp only
  rw [step,funext hx,funext hy]
  simp only [Option.map_some,eq]

def UniversalSchedule {w : ℕ} (a : Fits L w) (z : ℕ) : SchemeData L :=
  match (decode z : Option (ℕ ⊕ ℕ)) with
  | some (.inl n) => ProductScheme a n
  | some (.inr n) => (ParseScheme L n).getD (ProductScheme a 0)
  | none => ProductScheme a 0

theorem schedule_products {w : ℕ} (a : Fits L w) (n : ℕ) :
    ∃ i, UniversalSchedule a i = ProductScheme a n :=
  ⟨encode (Sum.inl n : ℕ ⊕ ℕ),by rw [UniversalSchedule,encodek]⟩

theorem schedule_parse {w : ℕ} (a : Fits L w) {G : SchemeData L} {n}
    (h : ParseScheme L n = some G) : ∃ i, UniversalSchedule a i = G :=
  ⟨encode (Sum.inr n : ℕ ⊕ ℕ),by rw [UniversalSchedule,encodek]; simp only [h,Option.getD_some]⟩

end
end SparseFO
