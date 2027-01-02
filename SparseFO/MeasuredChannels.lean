module
public import SparseFO.OperatedFile

@[expose] public section
open Function Finset
namespace SparseFO
variable {n m k : ℕ} {L : ℕ → Type} {T : Type} [Fintype (L 0)]
    (G : SchemeData L) [SchemeWiring G]

def runChannel (f : T ≃ Fin k) (t : ReadyTape n) (a : MarkInput n T) :=
  let v := measuredAnswer t (storeMarks f a)
  (rowRead v.2 0,v.1)

theorem measured_channels (D : StructureOn L (Fin m)) (E : Fin n → Fin n → Prop)
    (s : Simple E) (g : BitStore) (e : ShowsGraph g E) (f : T ≃ Fin k)
    (q : RequestKind G → GraphQuestion T 0) (c : ∀ j, CodeOrders n g (q j))
    (marks : (RowPalette G → Finset (Fin m)) → MarkInput n T)
    (sat : ∀ j M, Sat (assignment E (marks M)) (q j) Fin.elim0 ↔
      RealSat D (rowQuestions G j) M Empty.elim) :
    ∃ (r : RowBank G m) (B : ℝ), Responds D (rowQuestions G) r B := by
  let code := fun j => (writeObject n g f (q j) (c j)).map relocate
  let limit := fun j => 4*tapeQuery (code j)+1
  refine ⟨fun j M => runChannel f (code j) (marks M),((∑ j, limit j : ℕ):ℝ),?_⟩
  intro j M
  obtain ⟨_,r,u⟩ := answer_execution (code j) (storeMarks f (marks M))
  dsimp only [runChannel]
  rw [r]
  exact ⟨(answer_stored e s f (q j) (by decide) (c j) _ Fin.elim0).trans (sat j M),
    Nat.cast_le.mpr (u.trans (single_le_sum (f := limit) (fun _ _ => Nat.zero_le _) (mem_univ j)))⟩

end SparseFO
