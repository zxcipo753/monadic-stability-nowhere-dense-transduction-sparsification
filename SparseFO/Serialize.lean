module
public import SparseFO.CodeBlocks

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {X V P J : Type}

def EnumSize (J : Type) [Finite J] := @Fintype.card J (Fintype.ofFinite J)

def IndexEnum (J : Type) [Finite J] : J ≃ Fin (EnumSize J) :=
  @Fintype.equivFin J (Fintype.ofFinite J)

def ExtendNumbers [Finite J] (f : V → ℕ) : J ⊕ V → ℕ :=
  Sum.elim (fun j => (IndexEnum J j).val) (fun i => EnumSize J + f i)

def Serialize (c : SymbolIndex L) : {P V : Type} → RealFO L P V → (P → List ℕ) → (V → ℕ) → FormulaCode
  | _,_,.eq i j,_,f => .eq (f i) (f j)
  | _,_,@RealFO.atom _ _ _ _ r v,_,f => .rel (c ⟨_,r⟩) (List.ofFn (f ∘ v))
  | _,_,.mark i j,m,f => .neg (CodeAll (fun k => .neg (.eq (f j) k)) (m i))
  | _,_,.neg p,m,f => .neg (Serialize c p m f)
  | _,_,.conj p q,m,f => .both (Serialize c p m f) (Serialize c q m f)
  | _,_,@RealFO.allOf _ _ _ J _ p,m,f =>
    CodeAll (fun j => Serialize c (p j) m f)
      ((List.finRange (EnumSize J)).map (IndexEnum J).symm)
  | _,_,@RealFO.ex _ _ _ J _ p,m,f =>
    QuantifyBlock (EnumSize J)
      (Serialize c p (fun i => (m i).map (EnumSize J + ·)) (ExtendNumbers f))
  | _,_,.subst g u p,m,f => Serialize c p (m ∘ g) (f ∘ u)

def ListedMarks (d : X) (v : List X) (m : P → List ℕ) (a : P → Finset X) :=
  ∀ i x, x ∈ a i ↔ ∃ k ∈ m i, x = Lookup d v k

theorem lift_marks {d : X} {v : List X} {m : P → List ℕ} {a : P → Finset X}
    (h : ListedMarks d v m a) {n : ℕ} (u : Fin n → X) :
    ListedMarks d (List.ofFn u ++ v) (fun i => (m i).map (n + ·)) a := by
  intro i x
  rw [h]
  constructor
  · rintro ⟨k,e,g⟩
    exact ⟨_,List.mem_map.mpr ⟨k,e,rfl⟩,by rwa [lookup_back]⟩
  rintro ⟨_,e,g⟩
  obtain ⟨k,t,rfl⟩ := List.mem_map.mp e
  exact ⟨k,t,by rwa [lookup_back] at g⟩

theorem serialize_truth (c : SymbolIndex L) (H : CountModel X) (p : RealFO L P V)
    (m : P → List ℕ) (f : V → ℕ) (v : List X) (a : P → Finset X)
    (h : ListedMarks H.point v m a) :
    CodeSat H (Serialize c p m f) v ↔ RealSat (DecodedModel c H) p a (Lookup H.point v ∘ f) := by
  induction p generalizing v with
  | eq => exact Iff.rfl
  | atom r u => rw [Serialize,CodeSat,args_of_fn]; exact Iff.rfl
  | mark i j =>
    rw [Serialize,CodeSat,code_all,RealSat,h]
    simp only [CodeSat,comp_apply,not_forall,not_not,exists_prop]
  | neg _ ih => exact not_congr (ih _ _ v _ h)
  | conj _ _ ih jh => exact and_congr (ih _ _ _ _ h) (jh _ _ _ _ h)
  | subst g u p ih => exact ih _ _ v _ (fun i => h (g i))
  | @allOf P V J _ p ih =>
    rw [Serialize,code_all,RealSat]
    refine ⟨fun e j => (ih j m f v a h).mp (e j ?_),
      fun e j _ => (ih j m f v a h).mpr (e j)⟩
    exact List.mem_map.mpr ⟨IndexEnum J j,List.mem_finRange _,(IndexEnum J).symm_apply_apply j⟩
  | @ex P V J _ p ih =>
    rw [Serialize,quantify_block,RealSat]
    have step (u : Fin (EnumSize J) → X) :
        CodeSat H (Serialize c p (fun i => (m i).map (EnumSize J + ·))
          (ExtendNumbers f)) (List.ofFn u ++ v) ↔
        RealSat (DecodedModel c H) p a (Sum.elim (u ∘ IndexEnum J) (Lookup H.point v ∘ f)) := by
      rw [ih _ _ _ _ (lift_marks h u)]
      apply iff_of_eq
      apply congrArg (RealSat _ _ _)
      funext i
      rcases i with i|i
      · exact lookup_front H.point u v (IndexEnum J i)
      exact lookup_back H.point u v (f i)
    constructor
    · exact fun ⟨u,g⟩ => ⟨_,(step u).mp g⟩
    rintro ⟨b,g⟩
    refine ⟨b ∘ (IndexEnum J).symm,(step _).mpr ?_⟩
    simpa [comp_assoc] using g

def ClosedCode (c : SymbolIndex L) (p : Bare L Empty) := Serialize c p Empty.elim Empty.elim

theorem closed_code (c : SymbolIndex L) (H : CountModel X) (p : Bare L Empty) :
    CodeSat H (ClosedCode c p) [] ↔ Interp (DecodedModel c H) p Empty.elim := by
  apply (serialize_truth c H p Empty.elim Empty.elim [] Empty.elim (fun i => i.elim)).trans
  rw [show Lookup H.point [] ∘ (Empty.elim : Empty → ℕ) = Empty.elim by funext i; exact i.elim]
  exact Iff.rfl

end
end SparseFO
