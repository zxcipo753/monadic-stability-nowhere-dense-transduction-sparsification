module
public import SparseFO.RackBind

@[expose] public section
open Function Finset
namespace SparseFO

open Encodable
attribute [local instance] Encodable.decidableEqOfEncodable
variable {L : ℕ → Type} {I A V P J X Y : Type} {H : CountModel X}
    {d : CodeDeck L I A} {R : I → (A → X) → Y → Prop} {D : StructureOn L Y}

variable [Fintype I] [Encodable I] [Fintype A] [Encodable A]

theorem GoodDeck.code (g : GoodDeck H d R D) {p : RealFO L P V}
    (w : Wiring p) (m : P → Empty) (t : V → I) :
    AccurateOn H R t (deckCode d w m t) (RealSat D p (Empty.elim ∘ m)) := by
  induction w with
  | @eq _ _ i j => exact fun f u v e => g.equal (t ∘ AtTwo i j) (f ∘ Prod.map (AtTwo i j) id) u (v ∘ AtTwo i j) (fun z => e (AtTwo i j z))
  | @atom _ _ _ r a => exact fun f u v e => g.test r (t ∘ a) (f ∘ Prod.map a id) u (v ∘ a) (fun z => e (a z))
  | @mark _ _ i _ => exact (m i).elim
  | neg _ ih => exact fun f u v e => not_congr (ih m t f u v e)
  | conj _ _ ih jh => exact fun f u v e => and_congr (ih m t f u v e) (jh m t f u v e)
  | allOf _ ih =>
    intro f u v e
    rw [deckCode,sat_rAll]
    exact forall_congr' fun j => ih j m t f u v e
  | ex _ ih => exact g.bind t (ih m)
  | @subst _ _ _ _ a b _ _ ih => exact fun f u v e => ih (m ∘ a) (t ∘ b) (f ∘ Prod.map b id) u (v ∘ b) (fun z => e (b z))

theorem GoodDeck.sentence (g : GoodDeck H d R D) {p : Bare L Empty}
    (w : Wiring p) : CodeSat H (deckSentence d w) [] ↔ Interp D p Empty.elim := by
  have a := g.code w Empty.elim Empty.elim (fun i => i.1.elim) [] Empty.elim (fun i => i.elim)
  rw [show (Empty.elim : Empty → Finset Y) ∘ (Empty.elim : Empty → Empty) = Empty.elim
    by funext i; exact i.elim] at a
  exact a

end SparseFO
