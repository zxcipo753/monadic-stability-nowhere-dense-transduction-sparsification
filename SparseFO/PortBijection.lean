module
public import SparseFO.OutputGrowth
public import SparseFO.PrefixVisitBound

@[expose] public section
open Function Finset
namespace SparseFO
noncomputable section
variable {L : ℕ → Type} {X Y W U B N J T : Type} {n m k : ℕ}

def PortMatch (D : Facts T Unit Empty Y) (F : Facts T Unit Empty W)
    (p : X → Y) (q : X → W) (y : Y) (z : W) :=
  ∃ e : Y ≃ W, e y = z ∧ (∀ x, e (p x) = q x) ∧
    (∀ t a, D.unary t a ↔ F.unary t (e a)) ∧
    ∀ a b, D.binary () a b ↔ F.binary () (e a) (e b)

theorem lift_onto {f : Y → W} (h : Surjective f) : Surjective (MapPorts (B := B) f) := by
  intro w
  cases w with
  | marker => exact ⟨.marker,rfl⟩
  | base w =>
    obtain ⟨y,rfl⟩ := h w
    exact ⟨.base y,rfl⟩
  | left b w =>
    obtain ⟨y,rfl⟩ := h w
    exact ⟨.left b y,rfl⟩
  | right b w =>
    obtain ⟨y,rfl⟩ := h w
    exact ⟨.right b y,rfl⟩

theorem lift_colors {D : Facts U B N Y} {F : Facts U B N W} {f : Y → W}
    (one : ∀ u a, D.unary u a ↔ F.unary u (f a)) (zero : ∀ t, D.bit t ↔ F.bit t)
    (t : Tag U B N) (a : Vertex B Y) : Mark D t a ↔ Mark F t (MapPorts f a) := by
  cases t <;> cases a <;> simp only [Mark,MapPorts,one,zero]

theorem flag_match {A : J → Type} (i : J)
    {D : Facts (A i) Unit Empty Y} {F : Facts (A i) Unit Empty W}
    {p : X → Y} {q : X → W} {y : Y} {z : W} (h : PortMatch D F p q y z) :
    PortMatch (FlagHost i D y) (FlagHost i F z) p q y z := by
  obtain ⟨e,b,t,u,g⟩ := h
  refine ⟨e,b,t,?_,g⟩
  intro a x
  cases a with
  | inl j => simp only [FlagHost,← b,e.injective.eq_iff]
  | inr j =>
    exact exists_congr fun r => and_congr_right' (u r x)

end
end SparseFO
