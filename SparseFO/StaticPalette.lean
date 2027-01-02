module
public import SparseFO.ScatterPins

@[expose] public section
open Function Finset
namespace SparseFO
variable {m n d : ℕ} {L : ℕ → Type} {T Y : Type}

def edgeBits (z : Fin n ≃ Option Y) (edge : Y → Y → Bool) : BitStore :=
  ((List.finRange n).map fun i => ((List.finRange n).map fun j =>
    ((z i).bind fun x => (z j).map (edge x)).getD false).toArray).toArray

theorem edge_bits (z : Fin n ≃ Option Y) {G : Facts T Unit Empty Y} (edge : Y → Y → Bool)
    (h : ∀ i j, edge i j = true ↔ G.binary () i j) :
    ShowsGraph (edgeBits z edge) (fun i j => addIsolate (G.binary ()) (z i) (z j)) := by
  intro i j
  simp only [edgeBits,readStore,rowRead,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_eq_getElem (by simp : i.val < (List.finRange n).length)]
  simp [addIsolate]
  cases z i <;> cases z j <;> simp [h]

def staticMarks (z : Fin n ≃ Option Y) (a : SliceBits L m)
    (back : Option Y → Option (Fin m)) (color : T → Y → Bool) (edge : Y → Y → Bool) :
    MarkInput n (SmallTags L T) :=
  let cell := childCell numberedSlice a back color edge
  fun j => portVector fun i => match j with
    | .inl r => cell 0 r Fin.elim0
    | .inr r => cell 1 r (fun _ => z i)

theorem same_positions {d : ℕ} (q : StepSymbol L T d) (v : Fin d → Option Y)
    (l : d ≤ 1) : childArguments numberedSlice d q v = v := by
  cases q with
  | old | color | edge => rfl
  | cut _ _ _ =>
    funext i
    rw [childArguments,comp_apply]
    apply congrArg v
    exact Fin.ext (by omega)

theorem static_marks (z : Fin n ≃ Option Y) (a : SliceBits L m) (D : StructureOn L (Option (Fin m)))
    (r : ∀ k u v, a k u v = true ↔ D k u v) (G : Facts T Unit Empty Y) (p : Fin m → Y)
    (back : Option Y → Option (Fin m)) (ok : ∀ y x, back y = some x ↔ y = some (p x))
    (color : T → Y → Bool) (edge : Y → Y → Bool)
    (u : ∀ t y, color t y = true ↔ G.unary t y) (e : ∀ y w, edge y w = true ↔ G.binary () y w) :
    staticMarks z a back color edge = indexedMarks z (smallGraph D G p) := by
  funext j i
  apply Bool.eq_iff_iff.mpr
  simp only [staticMarks,port_vector,indexedMarks,decide_eq_true_eq]
  cases j with
  | inl b =>
    have h := child_cell numberedSlice a D r G p back ok color edge u e b Fin.elim0
    rw [same_positions _ _ (by decide)] at h
    exact h
  | inr b =>
    have h := child_cell numberedSlice a D r G p back ok color edge u e b (fun _ => z i)
    rw [same_positions _ _ (by decide)] at h
    exact h

end SparseFO
