module
public import SparseFO.RackStepRelations

@[expose] public section
open Function Finset
namespace SparseFO

variable {L : ℕ → Type} {I A U B X V T P : Type} [DecidableEq I] [Fintype I]
    [Fintype A] [Encodable A] [DecidableEq B] {F : Description L I A U B}
    {D : StructureOn L X} (c : SymbolIndex L) (d : DescriptionWiring F) (H : CountModel X)
variable {n : ℕ}

def tagMatches (F : Description L I A U B) (t : StepTag B I) : Bool :=
  decide (t = (some (some none),F.book.real))

omit [Fintype I] [Encodable A] in
theorem tag_matches (t : StepTag B I) (w : A → X)
    (y : Option (Vertex B (QNode F.book D))) (e : stepRep F D t w y) (x : X) :
    y = some (LocalPoint F D x) ↔ tagMatches F t = true ∧ w F.book.first = x := by
  obtain ⟨v,g,rfl⟩ := e
  rw [tagMatches,decide_eq_true_eq]
  constructor
  · intro z
    rcases t with ⟨_|(_|(_|⟨_|_,b⟩)),i⟩ <;>
      simp [stepPort,PortVertex,LocalPoint] at z
    have p : v = QReal F.book D x := z
    subst v
    have a : i = F.book.real := congrArg Sigma.fst g.choose_spec
    exact ⟨by rw [a],represented_real g⟩
  rintro ⟨rfl,rfl⟩
  obtain ⟨a,rfl⟩ := g
  change LiveCode F.book D F.book.real w at a
  unfold LiveCode QDom at a
  rw [ite_eq_left rfl] at a
  have eq : w = fun _ => w F.book.first := funext a
  exact congrArg (some ∘ Vertex.base) (congrArg (Sigma.mk F.book.real)
    (Subtype.ext (congrArg (CodeRow F.book D F.book.real) eq)))

def sliceCheck (F : Description L I A U B) (c : SymbolIndex L) (r : L n)
    (J : Finset (Fin n)) (t : Fin (Fintype.card (OldPosition J)) → StepTag B I) :
    RawCheck (Fin (Fintype.card (OldPosition J)) × A) :=
  rBind (J := Fin n) (rBoth
    (rAll fun i : OldPosition J => rBoth (rBool (tagMatches F (t (numberedSlice n J i))))
      (fun f => .eq (f (.inr (numberedSlice n J i,F.book.first))) (f (.inl i.val))))
    (fun f => shapedCell c r (fun i => decide (i ∉ J)) (f ∘ Sum.inl)))

theorem fill_mask (J : Finset (Fin n)) (b : Fin n → X) :
    (fun i => fillMode (decide (i ∉ J)) (b i)) = spliceTuple J (b ∘ Subtype.val) := by
  funext i
  by_cases h : i ∈ J <;> simp [spliceTuple,fillMode,h]

omit [Fintype I] [Encodable A] in
theorem slice_check (F : Description L I A U B) (r : L n) (J : Finset (Fin n)) (h : J.Nonempty)
    (G : Facts T Unit Empty (Vertex B (QNode F.book (prefixReduct (shaped c H)))))
    (t : Fin (Fintype.card (OldPosition J)) → StepTag B I) :
    AccurateOn H (stepRep F (prefixReduct (shaped c H))) t (sliceCheck F c r J t)
      (numericStep (shaped c H) G (LocalPoint F (prefixReduct (shaped c H))) _ (.cut r J h)) := by
  intro f u v e
  rw [sliceCheck,sat_rBind]
  let D := prefixReduct (shaped c H)
  have eq (b : Fin n → X) :
      CodeSat H (shapedCell c r (fun i => decide (i ∉ J)) (NumberBlock f ∘ Sum.inl)) (putBlock u b) ↔
        shaped c H _ r (spliceTuple J (b ∘ Subtype.val)) := by
    apply (shaped_cell _ _ _ H _ _).trans
    rw [← comp_assoc,put_block]
    exact iff_of_eq (congrArg (shaped c H _ r) (fill_mask J b))
  have bit (b : Fin n → X) (i : OldPosition J) :
      CodeSat H (rBoth (rBool (tagMatches F (t (numberedSlice n J i))))
        (fun g => .eq (g (.inr (numberedSlice n J i,F.book.first))) (g (.inl i.val)))
        (NumberBlock f)) (putBlock u b) ↔
        v (numberedSlice n J i) = some (LocalPoint F D (b i.val)) := by
    rw [rBoth,CodeSat,r_bool,CodeSat,tag_matches _ _ _ (e (numberedSlice n J i))]
    exact and_congr Iff.rfl (iff_of_eq (congrArg₂ Eq
      (congrFun (put_block H.point f u b) (.inr (numberedSlice n J i,F.book.first)))
      (congrFun (put_block H.point f u b) (.inl i.val))))
  constructor
  · rintro ⟨b,l,y⟩
    rw [sat_rAll] at l
    refine ⟨b ∘ Subtype.val,fun i => ?_,(eq b).mp y⟩
    simp only [comp_apply,slotMove,Equiv.symm_apply_apply]
    exact (bit b i).mp (l i)
  rintro ⟨a,l,y⟩
  let b := fun i => if p : i ∈ J then H.point else a ⟨i,p⟩
  have ab : b ∘ Subtype.val = a := by funext i; simp [b,i.property]
  refine ⟨b,(sat_rAll _ _ _).mpr (fun i => (bit b i).mpr ?_),(eq b).mpr (by rw [ab]; exact y)⟩
  have g := l i
  simp only [comp_apply,slotMove,Equiv.symm_apply_apply] at g
  rw [← congrFun ab i] at g
  exact g

end SparseFO
