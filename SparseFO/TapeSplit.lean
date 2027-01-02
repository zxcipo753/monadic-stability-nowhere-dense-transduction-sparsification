module
public import SparseFO.TapePositions

@[expose] public section
open Function Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {W X B : Type} {d : ℕ} {F : B → X → X → Prop} {π : X → X} {a b : X}
variable (A : Tape X B W) (P : PortPlan F π (Fuse a b π) d)

def AtPort (x y : X) := PortStamp (SplitKey A π a x) (P.number x y)

def SplitEdges (u v : Stamp W d) :=
  (∃ p q, A.edge p q ∧ u = KeepStamp d p ∧ v = KeepStamp d q) ∨
  (∃ x, u = LeftStamp d (SplitKey A π a x) ∧ v = EndStamp d (SplitKey A π a x)) ∨
  (∃ x, u = EndStamp d (SplitKey A π a x) ∧ v = LeftStamp d (SplitKey A π a x)) ∨
  (∃ x y, Declared F π (Fuse a b π) x y ∧ u = AtPort A P x y ∧ v = AtPort A P y x)

def SplitTape : Tape X B (Stamp W d) where
  before := StampLine A.before
  edge := SplitEdges A P
  opening u := (∃ o, A.opening o ∧ u = KeepStamp d o) ∨
    ∃ x, u = LeftStamp d (SplitKey A π a x)
  ink j u := (∃ p, A.ink j p ∧ u = KeepStamp d p) ∨
    ∃ x y, Declared F π (Fuse a b π) x y ∧ F j x y ∧ u = AtPort A P x y
  loc x := LiveStamp d (SplitKey A π a x)

variable {A P}

theorem stamp_levels (x : W) (u : W × Fin 2) :
    (KeepStamp d x).2.val = 0 ∧ (LeftStamp d u).2.val = 1 ∧
    (EndStamp d u).2.val = PortCount d+3 ∧ (LiveStamp d u).2.val = PortCount d+2 := by
  simp [KeepStamp,LeftStamp,EndStamp,LiveStamp]

theorem port_level (x y : X) :
    2 ≤ (AtPort A P x y).2.val ∧ (AtPort A P x y).2.val < PortCount d + 2 := by
  have := (P.number x y).isLt
  simp only [AtPort,PortStamp]; omega

theorem same_port (h : TapeOK A F (Fuse a b π)) {x y u v : X}
    (g : Declared F π (Fuse a b π) x y) (e : Declared F π (Fuse a b π) u v)
    (z : AtPort A P x y = AtPort A P u v) :
    π x = π u ∧ π y = π v := by
  have eq := (split_key h x u).mp (congrArg Prod.fst z)
  refine ⟨eq,P.unique _ _ _ _ g e eq (Fin.ext ?_)⟩
  have m : (P.number x y).val + 2 = (P.number u v).val + 2 := congrArg (fun w => w.2.val) z
  omega

theorem equal_ports {x y u v : X} (h : TapeOK A F (Fuse a b π))
    (m : π x = π u) (e : π y = π v) : AtPort A P x y = AtPort A P u v := by
  unfold AtPort
  rw [(split_key h x u).mpr m,P.same x y u v m e]

theorem split_simple (h : TapeOK A F (Fuse a b π)) : Simple (SplitEdges A P) := by
  constructor
  · rintro u (⟨p,q,e,rfl,g⟩|⟨x,rfl,g⟩|⟨x,rfl,g⟩|⟨x,y,e,rfl,g⟩)
    · exact h.matching.1.1 p (by rwa [← show p = q from congrArg Origin g] at e)
    · have := congrArg (fun w => w.2.val) g
      simp [LeftStamp,EndStamp] at this
    · have := congrArg (fun w => w.2.val) g
      simp [LeftStamp,EndStamp] at this
    exact e.1.1 ((split_key h x y).mp (congrArg Prod.fst g))
  rintro u v (⟨p,q,e,rfl,rfl⟩|⟨x,rfl,rfl⟩|⟨x,rfl,rfl⟩|⟨x,y,e,rfl,rfl⟩)
  · exact .inl ⟨q,p,h.matching.1.2 _ _ e,rfl,rfl⟩
  · exact .inr (.inr (.inl ⟨x,rfl,rfl⟩))
  · exact .inr (.inl ⟨x,rfl,rfl⟩)
  exact .inr (.inr (.inr ⟨y,x,declare_flip e,rfl,rfl⟩))

end
end SparseFO
