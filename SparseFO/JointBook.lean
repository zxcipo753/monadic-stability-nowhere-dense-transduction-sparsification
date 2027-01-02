module
public import SparseFO.PuncturedLanguage
public import SparseFO.BookGrowth
public import SparseFO.FiberTests

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {Ω : Type 1} {L T : ℕ → Type} {X : Ω → Type} {I A B U V : Type}
  {K : Structures L} {P : ∀ o, StructureOn L (X o)} {R : ∀ o, (V → X o) → Prop}

theorem ft_embed {E : ∀ o, StructureOn T (X o)} (σ : ∀ n, L n → T n)
    (e : ∀ o n r v, E o n (σ n r) v ↔ P o n r v) (h : FamilyTest P R) :
    FamilyTest E R := by
  obtain ⟨p,h⟩ := h
  exact ⟨RenameRel σ p,fun o v => (rename_rel (e o) p Empty.elim v).trans (h o v)⟩

variable [DecidableEq I] [Finite A] [Finite I] (F : Description L I A U B)
  (D : ∀ o, StructureOn L (Option (X o)))

abbrev oldData (o : Ω) := prefixReduct (D o)
abbrev oldNodes (o : Ω) := QNode F.book (oldData D o)

def ReadsCuts (H : ∀ o, StructureOn QuotientLang (oldNodes F D o)) :=
  ∀ n (r : L n) (J : Finset (Fin n)), FamilyTest H
    (fun o (v : OldPosition J → _) => ∃ w,
      (∀ i, v i = QReal F.book (oldData D o) (w i)) ∧ D o n r (spliceTuple J w))

abbrev richBase (x : ∀ o, X o) := pointedBase (fun o => puncture (D o)) x

theorem ft_rich (x : ∀ o, X o) {R : ∀ o, (V → X o) → Prop}
    (h : FamilyTest (pointedBase (oldData D) x) R) :
    FamilyTest (richBase D x) R :=
  ft_embed (fun _ => Sum.map Sum.inl id) (by rintro o n (r|r) v <;> exact Iff.rfl) h

theorem rich_projection [∀ o, Nontrivial (X o)] (x : ∀ o, X o) :
    ProjectionData (richBase D x) (addressMap F.book (oldData D))
      (forgetNode F.book (oldData D) x) := by
  have h := book_projection F.book (oldData D) x
  exact ⟨h.down,h.up,ft_rich D x h.same,ft_rich D x h.read⟩

variable [∀ n, Countable (L n)] [∀ o, Nontrivial (X o)]

omit [∀ n, Countable (L n)] in
theorem rich_cuts (x : ∀ o, X o) [Encodable (Σ n, ColorLang (Punctured L) Unit n)]
    [Encodable (Address I A)] :
    ReadsCuts F D (fullQuotient (richBase D x) (addressMap F.book (oldData D))) := by
  intro n r J
  let H := richBase D x
  let W := OldPosition J
  let q := addressMap F.book (oldData D)
  have h := rich_projection F D x
  have atCut : FamilyTest H (fun o (v : W → X o) => D o n r (spliceTuple J v)) :=
    ⟨.atom (.inl (.inr ⟨⟨n,r⟩,cutSlots J⟩)) (cutIndex J).symm,fun o v =>
      puncture_slice (D o) r J v⟩
  apply pull_names h.down
  let g : W → Address I A ⊕ Address I A → W ⊕ (W × Address I A) :=
    fun i => Sum.elim (fun a => .inr (i,a)) (fun _ => .inl i)
  apply ft_congr (ft_ex (ft_and (ft_all fun i => ft_pre h.same (g i)) (ft_pre atCut Sum.inl)))
  intro o v
  change (∃ w, (∀ i, Decoded (q o) v i = addressNode F.book (oldData D o) (fun _ => w i)) ∧
    D o n r (spliceTuple J w)) ↔ _
  simp only [address_real]
  rfl

theorem joint_book (low : SingletonBounds K) (x : ∀ o, X o)
    (mem : ∀ o, K _ (D o)) (ok : ∀ o, Interp (oldData D o) (SortCheck F) Empty.elim) :
    ∃ H : ∀ o, StructureOn QuotientLang (oldNodes F D o),
      SingletonBounds (RealFamily H) ∧ NamesBook F.book (oldData D) H ∧ ReadsCuts F D H := by
  let _ : Encodable (Σ n, ColorLang (Punctured L) Unit n) := Encodable.ofCountable _
  let _ : Encodable (Address I A) := Encodable.ofCountable _
  let H := fullQuotient (richBase D x) (addressMap F.book (oldData D))
  have h := rich_projection F D x
  have names : NamesBook F.book (oldData D) H :=
    fun p => pull_names h.down (ft_rich D x (address_pulls F.book (oldData D) x p))
  obtain ⟨p,pres⟩ := full_presents h
  obtain ⟨rules,cover⟩ := book_rules F names ok
  let K' := InputColors (CopyImage (punctureScheme L) K) Unit
  have lk : SingletonBounds K' := input_colors (one_copy_bounds _ low)
  have st : SingletonBounds (GeneratedSorts K' p rules) :=
    marked_bounds fun W _ E m u _ => sorts_history p rules lk W E m u
  refine ⟨H,family_low st ?_,names,rich_cuts F D x⟩
  intro o
  exact ⟨_,_,_,_,⟨puncture (D o),_,⟨_,_,mem o,_,_,puncture_read _⟩,rfl⟩,pres o,cover o⟩

end
end SparseFO
