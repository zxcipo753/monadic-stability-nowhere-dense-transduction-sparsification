module
public import SparseFO.RenderWork

@[expose] public section
open Function Filter Finset
open scoped Classical
namespace SparseFO
noncomputable section

variable {X Y B : Type} {r m : ℕ}

theorem minor_push {E : X → X → Prop} {G : Y → Y → Prop} {f : X → Y}
    (inj : Injective f) (edge : ∀ x y, E x y → G (f x) (f y))
    (u : CliqueMinor E r m) : CliqueMinor G r m := by
  obtain ⟨S,c,cen,dis,walk,touch⟩ := u
  refine ⟨fun i => PartImage f (S i),f ∘ c,fun i => ⟨_,cen i,rfl⟩,?_,?_,?_⟩
  · rintro i j _ ⟨x,h,rfl⟩ ⟨y,t,e⟩
    exact dis _ _ _ h (inj e ▸ t)
  · rintro i _ ⟨x,h,rfl⟩
    exact project_walk f (fun x y e => .inr (edge x y e)) (walk i x h)
  intro i j ne
  obtain ⟨x,y,a,b,g⟩ := touch i j ne
  exact ⟨_,_,⟨_,a,rfl⟩,⟨_,b,rfl⟩,edge _ _ g⟩

def MapPorts (f : X → Y) : Vertex B X → Vertex B Y
  | .base x => .base (f x)
  | .left b x => .left b (f x)
  | .right b x => .right b (f x)
  | .marker => .marker

theorem lift_inj {f : X → Y} (h : Injective f) : Injective (MapPorts (B := B) f) := by
  intro x y
  cases x <;> cases y <;> simp [MapPorts,h.eq_iff]

theorem lift_edge {U N : Type} {D : Facts U B N X} {F : Facts U B N Y}
    {f : X → Y} (h : Injective f) (t : ∀ b x y, D.binary b x y ↔ F.binary b (f x) (f y))
    (x y : Vertex B X) : Edge D x y ↔ Edge F (MapPorts f x) (MapPorts f y) := by
  cases x <;> cases y <;> simp [Edge,MapPorts,h.eq_iff,t]

variable {L : ℕ → Type} {I A U : Type} {n : ℕ} [DecidableEq I] [Finite A]
    (F : Description L I A U B) (c : SymbolIndex L) [DecidableEq X] (H : FiniteTable X)
    (layout : LayoutCode A) (e : CandidateOrder I A X n)

theorem packed_exclusion (ban : ¬ CliqueMinor (Edge (LocalFacts F (SuppliedData c H))) r m) :
    ¬ CliqueMinor (Edge (PackedFacts F c H layout e)) r m := by
  have inj := (row_bijection (scan_rows F c H layout e)).1
  exact fun g => ban (minor_push (lift_inj inj)
    (fun x y => (lift_edge inj (packed_edges F c H layout e) x y).mp) g)

end
end SparseFO
