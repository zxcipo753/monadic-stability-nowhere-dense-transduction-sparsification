module
public import SparseFO.RackPigment

@[expose] public section
open Function Finset
namespace SparseFO

open Encodable
attribute [local instance] Encodable.decidableEqOfEncodable
variable {L : ℕ → Type} {I A V P J X Y : Type} {H : CountModel X}
    {d : CodeDeck L I A} {R : I → (A → X) → Y → Prop} {D : StructureOn L Y}

variable [Fintype A] [Encodable A] [Fintype I] [Encodable I]

def colorDeck (d : CodeDeck L I A) (g : P → J) [Encodable J] : CodeDeck (ColorLang L P) I A where
  domain := d.domain
  equal := d.equal
  test
    | .inl r,t => d.test r t
    | .inr (p,i),t => fun f => readPigment d (g p) (t i) (f ∘ Prod.mk i)

theorem GoodDeck.colors (h : GoodDeck H d R D) (g : P → J) [Encodable J] :
    GoodDeck H (colorDeck d g) R (Colored D (pigment H R ∘ g)) := by
  refine ⟨h.onto,h.domain,h.equal,?_⟩
  rintro n (r|⟨p,i⟩) t f u v a
  · exact h.test r _ _ _ v a
  exact h.pig (g p) _ (f ∘ Prod.mk i) u _ (a i)

def evenIndex (c : SymbolIndex L) : SymbolIndex L :=
  ⟨fun i => 2*c i,fun i j h => c.injective (by simpa using h)⟩

omit [Fintype I] in
theorem even_decoded [Encodable P] (c : SymbolIndex L) (R : I → (A → X) → Y → Prop) (M : P → Set Y) :
    DecodedModel (evenIndex c) (colorOver H R M) = DecodedModel (evenIndex c) H :=
  funext fun _ => funext fun _ => funext fun _ => propext (even_over R M _ _)

def manyPoints : RawCheck Empty :=
  rBind (J := TwoRoles) fun f => .neg (.eq (f (.inl (.inl ()))) (f (.inl (.inr ()))))

theorem many_points (H : CountModel X) :
    CodeSat H (manyPoints Empty.elim) [] ↔ Nontrivial X := by
  rw [manyPoints,sat_rBind]
  have ok (w : TwoRoles → X) (i : TwoRoles) :
      Lookup H.point (putBlock [] w) (NumberBlock (J := TwoRoles) (V := Empty)
        Empty.elim (.inl i)) = w i :=
    congrFun (put_block H.point (Empty.elim : Empty → ℕ) [] w) (.inl i)
  simp only [CodeSat,ok]
  exact ⟨fun ⟨w,e⟩ => ⟨_,_,e⟩,fun ⟨x,y,e⟩ => ⟨AtTwo x y,e⟩⟩

end SparseFO
