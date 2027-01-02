module
public import SparseFO.BookPoints

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {Ω : Type 1} {L : ℕ → Type} {X : Ω → Type} {I J : Type} {n m : ℕ}
    {D : PoolData L X}

variable {s : BuiltPanel D} {A : ∀ o, StructureOn L (X o)}
    {c : PanelCodes s} {P : SortBook L (IndexTag s) (PadWidth c)}

variable (h : BookFit A c P)

variable {V : Type} [Finite V]
abbrev PadTable (c : PanelCodes s) (V : Type) := RawTable L (IndexTag s) (PadWidth c) V

def Issued (P : SortBook L (IndexTag s) (PadWidth c)) (A : ∀ o, StructureOn L (X o))
    (f : PadTable c V) (R : ∀ o, (V → QNode P (A o)) → Prop) :=
  (∀ o, InvariantTable P (A o) f) ∧ ∀ o v, (QLift P f).run (A o) v ↔ R o v

theorem issue_on_shows (f : PadTable c V) (R : ∀ o, (V → QNode P (A o)) → Prop)
    (e : ∀ o t w v, Shows P (A o) t w v → (Interp (A o) (f t) w ↔ R o v)) : Issued P A f R := by
  have t (o v) : (QLift P f).run (A o) v ↔ R o v := by
    refine ⟨fun ⟨_,_,q,h⟩ => (e _ _ _ _ q).mp h,?_⟩
    intro g
    obtain ⟨l,w,m⟩ := shows_onto v
    exact ⟨l,w,m,(e _ _ _ _ m).mpr g⟩
  exact ⟨fun _ _ _ _ g => (e _ _ _ _ g).trans (t _ _).symm,t⟩

variable [Encodable (Σ n, L n)] [Fintype V] [DecidableEq V] [Encodable V] (pull : RealPull A D)
include pull

theorem issue_table (b : (V → IndexTag s) → Prop) (p : Bare (PoolLang L) V) :
    ∃ f : PadTable c V, PrintedTable L f ∧ Issued P A f (fun o v => b (fun i => (v i).1) ∧
      Interp (D o) p (NodeAt h o ∘ v)) := by
  let W := fun (t : V → IndexTag s) i => c (t i)
  let l (t) : TagSlots (W t) → V × PadWidth c := fun z => (z.1,PadSlot c (t z.1) z.2)
  have ex (t) := ft_and (ft_const A (b t)) (ft_pre (read_down (W t) pull p) (l t))
  choose a e using fun t => family_number (ex t)
  let f : PadTable c V := fun t => TestNumber _ _ _ (a t)
  have pr : PrintedTable L f := ⟨Encodable.encode a,by unfold TableNumber; rw [from_number]⟩
  refine ⟨f,pr,issue_on_shows f _ ?_⟩
  intro o t w v m
  have r : ReadsTags (W t) o (w ∘ l t) (NodeAt h o ∘ v) := fun i => node_at h (m i)
  apply (e _ _ _).trans
  apply and_congr (iff_of_eq (congrArg b (shows_tags m)))
  exact ⟨fun ⟨z,g,t⟩ => reads_single _ g r ▸ t,fun t => ⟨_,r,t⟩⟩

theorem issue_free (p : Bare (PoolLang L) V) :
    ∃ f : PadTable c V, PrintedTable L f ∧ Issued P A f (fun o v => Interp (D o) p (NodeAt h o ∘ v)) := by
  obtain ⟨f,g,t,e⟩ := issue_table h pull (fun _ => True) p
  exact ⟨f,g,t,fun o v => (e o v).trans (iff_of_eq (true_and _))⟩

def SupplyRule (h : BookFit A c P) (i : IndexTag s) (t : V → IndexTag s)
    (p : Bare (PoolLang L) (V ⊕ Unit)) (f : PadTable c (V ⊕ Unit)) :=
  Issued P A f (fun o v => (fun j => (v j).1) = Sum.elim t (Point i) ∧
    Interp (D o) p (NodeAt h o ∘ v))

theorem issue_rule (i : IndexTag s) (t : V → IndexTag s) (p : Bare (PoolLang L) (V ⊕ Unit)) :
    ∃ f, PrintedTable L f ∧ SupplyRule h i t p f := issue_table h pull (fun a => a = Sum.elim t (Point i)) p

end
end SparseFO
